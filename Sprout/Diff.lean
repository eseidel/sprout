import Sprout.Check
import Sprout.Model

/-!
# Checking the translation against the interpreter

Proofs are about the translated app (`Sprout.Emit`), so the translation has to mean what
the source means. This runs both side by side on the same random taps and replies, from
launch, and compares every step they produce: what was done, the requests sent and the
screen drawn. Replies are the contract's examples (`<server>_replies`), the same ones in
both.
-/

namespace Sprout.Diff

open Check

def Step.show (s : Step) : String :=
  s.did.show ++ " | sent " ++ ", ".intercalate (s.sent.map fun q => s!"#{q.id} {q.body.show}") ++
    " | " ++ (Value.list s.screen).show

/-- A small deterministic random number generator. -/
def lcg (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

/-- A random number below 65536 from the generator's state (its high bits: the low ones
repeat with short periods). -/
def bits (seed : Nat) : Nat := seed / 32768

/-- One run of `n` random steps from `seed`: `none` if the two agree throughout, or where
they first differ. -/
def run {S M Q R : Type} (p : Program) (a : Model S M Q R)
    (examples : Q → Except String (List R)) (seed n : Nat) : Option String := Id.run do
  let show2 {α} (e : Except String α) : String := match e with
    | .ok _ => "ok" | .error m => s!"error {m}"
  let w0 := launchW p
  let m0 := a.start
  match w0, m0 with
  | .error _, .error _ => return none
  | .ok w0, .ok (mw, ms) =>
    let (s0, ids0, next0) := stepTo p w0 .launch [] 0
    if Step.show s0 != Step.show ms then return some s!"launch: {Step.show s0} vs {Step.show ms}"
    let mut w := w0
    let mut ids := ids0
    let mut next := next0
    let mut mw := mw
    let mut seed := seed
    for i in [0:n] do
      seed := lcg seed
      let items := (view p w.st).toOption.getD []
      let centres := buttonCentres items
      let tapNow := w.pending.isEmpty || bits seed % 2 == 0
      seed := lcg seed
      if tapNow then
        let r := bits seed
        let pos : Pos := if centres.isEmpty || r % 5 == 0 then
            (((bits (lcg seed)) % 96 : Nat), ((bits (lcg (lcg seed))) % 160 : Nat))
          else centres[(r / 5) % centres.length]!
        let label := (labelAt items pos).getD ""
        match tapW p w pos, a.tap mw pos with
        | .ok w', .ok (mw', ms) =>
          let (s, ids', next') := stepTo p w' (.tap pos label) ids next
          if Step.show s != Step.show ms then
            return some s!"step {i}, tap {pos}:\n  interpreter {Step.show s}\n  model       {Step.show ms}"
          w := w'; ids := ids'; next := next'; mw := mw'
        | x, y =>
          if show2 x != show2 y || x.isOk then
            return some s!"step {i}, tap {pos}: interpreter {show2 x}, model {show2 y}"
          return none
      else
        let k := bits seed % w.pending.length
        seed := lcg seed
        let some (srv, req) := w.pending[k]? | return some "no pending request"
        let some (_, mq) := mw.pending[k]? | return some s!"step {i}: the model has no request {k}"
        match allowedReplies p w k, examples mq with
        | .ok rs, .ok mrs =>
          if rs.length != mrs.length then return some s!"step {i}: {rs.length} vs {mrs.length} replies"
          if rs.isEmpty then return none
          let j := bits seed % rs.length
          let q : Request := { server := srv, body := req, id := ids.getD k 0 }
          let some mr := mrs[j]? | return some "no reply"
          match deliver p w k rs[j]!, a.answer mw k mr with
          | .ok w', .ok (mw', ms) =>
            let (s, ids', next') := stepTo p w' (.reply q rs[j]!) (ids.eraseIdx k) next
            if Step.show s != Step.show ms then
              return some s!"step {i}, reply {k} {j}:\n  interpreter {Step.show s}\n  model       {Step.show ms}"
            w := w'; ids := ids'; next := next'; mw := mw'
          | x, y =>
            if show2 x != show2 y || x.isOk then
              return some s!"step {i}, reply {k} {j}: interpreter {show2 x}, model {show2 y}"
            return none
        | _, _ => return some s!"step {i}: the examples failed"
    return none
  | x, y => return some s!"launch: interpreter {show2 x}, model {show2 y}"

end Sprout.Diff
