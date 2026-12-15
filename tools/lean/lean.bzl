"""Lean, only ever run under a memory cap (tools/lean/capped).

Each module is compiled by its own action, which sees only the modules it lists as deps.
`gb` is both what Bazel schedules by and the cap the process is killed at.
"""

LeanInfo = provider(fields = {
    "private": "depset: the bodies and proofs of every Lean `module` among them, which only non-modules, `refute` and a module's own proofs may see",
    "own_private": "depset: the same, of this module alone",
    "modules": "depset of (name, olean, private parts): the same, by name",
    "oleans": "depset: this module's compiled file and those of everything it imports",
    "objects": "depset: the same, as object files",
})

_TOOLS = {
    "_capped": attr.label(default = "//:tools/lean/capped", allow_single_file = True),
    "_lean": attr.label(default = "@lean//:bin/lean", allow_single_file = True),
    "_leanc": attr.label(default = "@lean//:bin/leanc", allow_single_file = True),
}

_ENV = {"PATH": "/usr/bin:/bin", "LEAN_NUM_THREADS": "4"}

# Bazel needs a top-level function per amount.
def _gb1(_os, _n):
    return {"cpu": 1, "memory": 1024}

def _gb2(_os, _n):
    return {"cpu": 2, "memory": 2048}

def _gb4(_os, _n):
    return {"cpu": 2, "memory": 4096}

def _gb8(_os, _n):
    return {"cpu": 4, "memory": 8192}

_RESOURCES = {1: _gb1, 2: _gb2, 4: _gb4, 8: _gb8}

_GB = attr.int(default = 4, values = [1, 2, 4, 8])

def _oleans(deps):
    return depset(transitive = [d[LeanInfo].oleans for d in deps])

def _private(deps):
    return depset(transitive = [d[LeanInfo].private for d in deps])

def _run_lean(ctx, src, module, args, outputs, stdout = None, allow_errors = False, sees = None):
    """`sees`: the private parts this file may read; by default, all of them."""
    # The module's name, said outright: Lean would otherwise work it out from the file's
    # path, which under Bazel is a symlink to somewhere else.
    arts = {}
    if sees != None:  # a sealed module: Lean is told of no private part but its own code's
        own = [d.label for d in ctx.attr.own]
        for m in depset(transitive = [d[LeanInfo].modules for d in ctx.attr.deps]).to_list():
            arts[m.name] = [[m.olean.path] + [p.path for p in m.parts[:2]], [m.parts[3].path, m.parts[2].path]] if m.label in own else [[m.olean.path]]
    setup = ctx.actions.declare_file(ctx.label.name + ".setup.json")
    ctx.actions.write(setup, json.encode({
        "name": module,
        "isModule": False,
        "importArts": arts,
        "dynlibs": [],
        "plugins": [],
        "options": {},
    }))
    ctx.actions.run(
        executable = ctx.file._capped,
        arguments = ["--gb", str(ctx.attr.gb)] +
                    (["--stdout", stdout.path] if stdout else []) +
                    (["--allow", "1"] if allow_errors else []) +
                    # Lean's own limit, a little lower, so it usually stops itself with a message.
                    ["--", ctx.file._lean.path, "-M", str(ctx.attr.gb * 1024 - 256), "--setup", setup.path] + args + [src.path],
        inputs = depset([src, setup, ctx.file._lean], transitive = [_oleans(ctx.attr.deps), _private(ctx.attr.deps) if sees == None else sees]),
        outputs = outputs,
        env = dict(_ENV, LEAN_PATH = ctx.bin_dir.path),
        resource_set = _RESOURCES[ctx.attr.gb],
        mnemonic = "Lean",
        progress_message = "Lean %{label}",
    )

def _module_impl(ctx):
    name = ctx.file.src.short_path.removesuffix(".lean")
    olean = ctx.actions.declare_file(name + ".olean")
    c = ctx.actions.declare_file(name + ".c")
    o = ctx.actions.declare_file(name + ".o")
    parts = [ctx.actions.declare_file(name + e) for e in (".olean.server", ".olean.private", ".ir", ".ir.sig")] if ctx.attr.sealed else []
    _run_lean(
        ctx,
        ctx.file.src,
        name.replace("/", "."),
        ["-o", olean.path, "-c", c.path],
        [olean, c] + parts,
        # What a sealed module imports, it sees from outside; `import all` only where `own` says.
        sees = depset(transitive = [d[LeanInfo].own_private for d in ctx.attr.own]) if ctx.attr.sealed else None,
    )
    ctx.actions.run(
        executable = ctx.file._capped,
        arguments = ["--gb", "2", "--", ctx.file._leanc.path, "-c", "-O3", "-DNDEBUG", "-o", o.path, c.path],
        inputs = [c, ctx.file._leanc],
        outputs = [o],
        env = _ENV,
        resource_set = _gb2,
        mnemonic = "LeanC",
    )
    return [
        DefaultInfo(files = depset([olean])),
        LeanInfo(
            oleans = depset([olean], transitive = [_oleans(ctx.attr.deps)]),
            modules = depset([struct(name = name.replace("/", "."), label = ctx.label, olean = olean, parts = tuple(parts))], transitive = [d[LeanInfo].modules for d in ctx.attr.deps]),
            private = depset(parts, transitive = [_private(ctx.attr.deps)]),
            own_private = depset(parts),
            objects = depset([o], transitive = [d[LeanInfo].objects for d in ctx.attr.deps]),
        ),
    ]

_lean_module = rule(
    implementation = _module_impl,
    attrs = dict(
        _TOOLS,
        src = attr.label(allow_single_file = [".lean"], mandatory = True),
        deps = attr.label_list(providers = [LeanInfo]),
        own = attr.label_list(providers = [LeanInfo], doc = "modules whose bodies this one may see"),
        sealed = attr.bool(doc = "the file starts with `module`"),
        gb = _GB,
    ),
)

def lean_modules(modules, gb = {}, sealed = [], own = {}):
    """One target per module: `modules` maps each path to the paths it imports."""
    for path, imports in modules.items():
        _lean_module(
            name = path,
            src = path + ".lean",
            deps = [":" + i for i in imports],
            gb = gb.get(path, 4),
            sealed = path in sealed,
            own = [":" + i for i in own.get(path, [])],
        )

def _binary_impl(ctx):
    binary = ctx.actions.declare_file(ctx.label.name + ".bin")
    objects = depset(transitive = [d[LeanInfo].objects for d in ctx.attr.deps]).to_list()
    ctx.actions.run(
        executable = ctx.file._capped,
        arguments = ["--gb", "2", "--", ctx.file._leanc.path, "-o", binary.path] + [o.path for o in objects],
        inputs = objects + [ctx.file._leanc],
        outputs = [binary],
        env = _ENV,
        resource_set = _gb2,
        mnemonic = "LeanLink",
    )
    capped = ctx.actions.declare_file(ctx.label.name + ".capped")
    ctx.actions.symlink(output = capped, target_file = ctx.file._capped, is_executable = True)
    launcher = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.expand_template(
        template = ctx.file._launcher,
        output = launcher,
        substitutions = {"@GB@": str(ctx.attr.gb)},
        is_executable = True,
    )
    return [DefaultInfo(
        executable = launcher,
        files = depset([launcher, binary, capped]),
        runfiles = ctx.runfiles([binary, capped]),
    )]

lean_binary = rule(
    implementation = _binary_impl,
    executable = True,
    attrs = dict(
        _TOOLS,
        deps = attr.label_list(providers = [LeanInfo]),
        gb = _GB,
        _launcher = attr.label(default = "//:tools/lean/launcher.sh", allow_single_file = True),
    ),
)

def _output_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".txt")
    _run_lean(ctx, ctx.file.src, "Main", [], [out], stdout = out, allow_errors = ctx.attr.allow_errors)
    return [DefaultInfo(files = depset([out]))]

# What Lean prints for a file that nothing imports.
lean_output = rule(
    implementation = _output_impl,
    attrs = dict(
        _TOOLS,
        src = attr.label(allow_single_file = [".lean"], mandatory = True),
        deps = attr.label_list(providers = [LeanInfo]),
        gb = _GB,
        allow_errors = attr.bool(),
    ),
)

# The compiled files of `deps` and everything they import, for a genrule's srcs.
lean_closure = rule(
    implementation = lambda ctx: [DefaultInfo(files = depset(transitive = [_oleans(ctx.attr.deps), _private(ctx.attr.deps)]))],
    attrs = {"deps": attr.label_list(providers = [LeanInfo])},
)
