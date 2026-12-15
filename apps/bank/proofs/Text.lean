import apps.bank.proofs.Screens
import Std.Data.String.ToNat

/-! # Bank: what its text says, read back

Promises read days and amounts off the screen (`daysBack?`, `dollarsOf?`). These say that
what `days_ago` and `dollars` write reads back as what it was written from. -/

namespace Bank.Proof.Text
open Sprout Sprout.Clean Sprout.Lemmas Promises.Bank Bank.Proof.Screens

/-! ## Numbers -/

/-- The number some digits write. -/
def value (cs : List Char) : Nat := Nat.ofDigitChars 10 cs 0

theorem value_append (a b : List Char) : value (a ++ b) = 10 ^ b.length * value a + value b := by
  simp only [value, Nat.ofDigitChars_append]
  rw [Nat.ofDigitChars_eq_ofDigitChars_zero]

theorem toNat!_digits {s : String} (h0 : s ≠ "") (h : ∀ c ∈ s.toList, c.isDigit = true) :
    s.toNat! = value s.toList := by
  have hn := String.isNat_of_isDigit h0 h
  have e := String.toNat?_eq_some_ofDigitChars hn
  have f : s.toList.filter (· != '_') = s.toList := by
    rw [List.filter_eq_self]
    intro c hc
    have := h c hc
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    simp at this
  rw [f] at e
  have hn' : s.toSlice.isNat = true := hn
  have e' : s.toSlice.toNat? = some (value s.toList) := e
  show s.toSlice.toNat! = _
  simp only [String.Slice.toNat?, hn', if_true, Option.some.injEq] at e'
  simp only [String.Slice.toNat!, hn', if_true, e']

/-- A number under 1000: at most 3 digits, which write it. -/
def smallOk (cs : List Char) (k : Nat) : Bool :=
  cs.all Char.isDigit && !cs.isEmpty && decide (cs.length ≤ 3) && value cs == k

theorem small_digits {k : Nat} (h : k < 1000) : smallOk (toString (k : Int)).toList k = true := by
  have : (List.range 1000).all (fun k => smallOk (toString (k : Int)).toList k) = true := by decide +kernel
  exact List.all_eq_true.mp this k (List.mem_range.mpr h)

theorem pad3_digits {n : Int} {s : String} (h : «pad3» n = .ok s) (h0 : 0 ≤ n) (h1 : n < 1000) :
    s.toList.all Char.isDigit = true ∧ s.toList.length = 3 ∧ (value s.toList : Int) = n := by
  have : (List.range 1000).all (fun k => match «pad3» (k : Int) with
      | .ok s => s.toList.all Char.isDigit && s.toList.length == 3 && value s.toList == k
      | .error _ => false) = true := by decide +kernel
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have := List.all_eq_true.mp this k (List.mem_range.mpr (by omega))
  rw [h] at this
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, by rw [this.2]⟩

/-! ## Dollar amounts -/

def Commaed (c : Char) : Prop := c.isDigit = true ∨ c = ','

def digitsOf (cs : List Char) : List Char := cs.filter (· != ',')

theorem digitsOf_digits {cs : List Char} (h : ∀ c ∈ cs, c.isDigit = true) : digitsOf cs = cs := by
  rw [digitsOf, List.filter_eq_self]
  intro c hc
  have := h c hc
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  simp at this

theorem commas_go_ok : ∀ (fuel : Nat) (n : Int) (s : String), «commas».go fuel n = .ok s → 0 ≤ n →
    (∀ c ∈ s.toList, Commaed c) ∧ digitsOf s.toList ≠ [] ∧ (value (digitsOf s.toList) : Int) = n ∧
      ∀ k : Nat, n < 1000 ^ (k + 1) → s.toList.length ≤ 4 * k + 3
  | 0, _, _, h, _ => by simp [«commas».go, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, n, s, h, h0 => by
    simp only [«commas».go] at h
    split at h
    · rename_i hn
      simp only [decide_eq_true_eq] at hn
      simp only [pure_ok] at h; subst h
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have := small_digits (k := k) (by omega)
      simp only [smallOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, List.all_eq_true] at this
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
      rw [digitsOf_digits h1]
      exact ⟨fun c hc => Or.inl (h1 c hc), h2, by rw [h4], fun _ _ => by omega⟩
    · rename_i hn
      simp only [decide_eq_true_eq] at hn
      simp only [bind_ok, pure_ok, sdiv_ok_iff, smod_ok_iff] at h
      obtain ⟨q, ⟨rfl, _⟩, a, ha, m, ⟨rfl, _⟩, p, hp, rfl⟩ := h
      rw [Int.tdiv_eq_ediv_of_nonneg h0] at ha
      rw [Int.tmod_eq_emod_of_nonneg h0] at hp
      obtain ⟨a1, a2, a3, a4⟩ := commas_go_ok fuel _ _ ha (by omega)
      obtain ⟨p1, p2, p3⟩ := pad3_digits hp (by omega) (by omega)
      rw [List.all_eq_true] at p1
      have e : digitsOf (a ++ "," ++ p).toList = digitsOf a.toList ++ p.toList := by
        have := digitsOf_digits p1
        simp only [digitsOf] at this ⊢
        simp only [String.toList_append, List.filter_append, this]
        simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        simp only [String.toList_append, List.mem_append] at hc
        rcases hc with (hc | hc) | hc
        · exact a1 c hc
        · right; simpa using hc
        · exact Or.inl (p1 c hc)
      · rw [e]; intro h; exact a2 (List.append_eq_nil_iff.mp h).1
      · rw [e, value_append, p2, show 10 ^ 3 = 1000 from rfl]; omega
      · intro k hk
        cases k with
        | zero => rw [show (1000 : Int) ^ (0 + 1) = 1000 from rfl] at hk; omega
        | succ k =>
          have := a4 k (by
            rw [Int.pow_succ] at hk
            exact Int.ediv_lt_of_lt_mul (by decide) hk)
          simp only [String.toList_append, List.length_append, p2]
          have : (",".toList).length = 1 := by decide
          omega

theorem commaed_upper {c : Char} (h : Commaed c) : c.toUpper = c := by
  rcases h with h | h
  · exact digit_toUpper h
  · subst h; decide

/-- Read digits and commas after a `$`. -/
theorem dollarsOf?_chars {s : String} {cs : List Char} {neg : Bool}
    (hs : s.toList = (if neg then ['-', '$'] else ['$']) ++ cs ∨ (neg = false ∧ s.toList = ['+', '$'] ++ cs))
    (hc : ∀ c ∈ cs, Commaed c) (h0 : digitsOf cs ≠ []) :
    dollarsOf? s = some (if neg then -(value (digitsOf cs) : Int) else value (digitsOf cs)) := by
  have hd : (digitsOf cs).all Char.isDigit = true := by
    rw [List.all_eq_true]
    intro c hc'
    simp only [digitsOf, List.mem_filter, bne_iff_ne, ne_eq] at hc'
    rcases hc c hc'.1 with h | h
    · exact h
    · exact absurd h hc'.2
  have hv : (String.ofList (digitsOf cs)).toNat! = value (digitsOf cs) := by
    rw [toNat!_digits]
    · rw [String.toList_ofList]
    · intro e; apply h0
      have := congrArg String.toList e
      simpa using this
    · rw [String.toList_ofList]; exact List.all_eq_true.mp hd
  have he : (digitsOf cs).isEmpty = false := by simpa using h0
  simp only [digitsOf] at hd hv he
  rcases hs with hs | ⟨rfl, hs⟩
  · cases neg <;> simp [dollarsOf?, hs, he, hd, hv, digitsOf]
  · simp [dollarsOf?, hs, he, hd, hv, digitsOf]

/-- An amount as `dollars` writes it, or with a `+` in front, reads back as itself, is the
same in capitals, and is short. -/
theorem dollars_reads {n : Int} {s : String} (h : «dollars» n = .ok s) :
    dollarsOf? s = some n ∧ s.toUpper = s ∧ (0 ≤ n → dollarsOf? ("+" ++ s) = some n) ∧
      (∃ c, s.toList.head? = some c ∧ (c = '$' ∨ c = '-')) ∧
      ((-1000000000000 < n ∧ n < 1000000000000) → s.length ≤ 17) := by
  have same : ∀ (p : String) (t : String), p.toUpper = p → (∀ c ∈ t.toList, Commaed c) →
      (p ++ t).toUpper = p ++ t := by
    intro p t hp ht
    apply String.toList_inj.mp
    rw [toUpper_toList, up_append, String.toList_append, ← toUpper_toList, hp]
    congr 1
    exact (List.map_congr_left (g := id) (fun c hc => commaed_upper (ht c hc))).trans (List.map_id _)
  simp only [«dollars»] at h
  split at h
  · rename_i hn
    simp only [decide_eq_true_eq] at hn
    simp only [bind_ok, pure_ok, chk_ok_iff] at h
    obtain ⟨_, ⟨rfl, _⟩, t, ht, rfl⟩ := h
    obtain ⟨t1, t2, t3, t4⟩ := commas_go_ok _ _ _ ht (by omega)
    refine ⟨?_, same _ _ (by decide +kernel) t1, fun h => by omega, ⟨'-', head_append (by decide), Or.inr rfl⟩, fun hb => ?_⟩
    · rw [dollarsOf?_chars (neg := true) (cs := t.toList) (Or.inl (by simp [String.toList_append])) t1 t2]
      simp only [if_true, t3]; congr 1; omega
    · have := t4 3 (by omega)
      rw [← String.length_toList, String.toList_append, List.length_append]
      have : ("-$".toList).length = 2 := by decide
      omega
  · rename_i hn
    simp only [decide_eq_true_eq] at hn
    simp only [bind_ok, pure_ok] at h
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨t1, t2, t3, t4⟩ := commas_go_ok _ _ _ ht (by omega)
    refine ⟨?_, same _ _ (by decide +kernel) t1, fun _ => ?_, ⟨'$', head_append (by decide), Or.inl rfl⟩, fun hb => ?_⟩
    · rw [dollarsOf?_chars (neg := false) (cs := t.toList) (Or.inl (by simp [String.toList_append])) t1 t2]
      simp [t3]
    · rw [dollarsOf?_chars (neg := false) (cs := t.toList) (Or.inr ⟨rfl, by simp [String.toList_append]⟩) t1 t2]
      simp [t3]
    · have := t4 3 (by omega)
      rw [← String.length_toList, String.toList_append, List.length_append]
      have : ("$".toList).length = 1 := by decide
      omega

theorem dollarsOf?_none {s : String} {c : Char} (h : s.toList.head? = some c)
    (h1 : c ≠ '$') (h2 : c ≠ '-') (h3 : c ≠ '+') : dollarsOf? s = none := by
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons a as =>
    simp only [hs, List.head?_cons, Option.some.injEq] at h
    subst h
    simp only [dollarsOf?, hs]
    split <;> rename_i heq
    · split at heq <;> simp_all
    · rfl

/-! ## `splitOn`, worked out

Lean can't evaluate `String.splitOn` itself, whose recursion isn't structural. -/

open String in
/-- `String.splitOnAux`, for at most so many steps. -/
def splitF (s sep : String) : Nat → (b i j : Pos.Raw) → List String → Option (List String)
  | 0, _, _, _, _ => none
  | f + 1, b, i, j, r =>
    if i.atEnd s then some ((b.extract s i) :: r).reverse
    else if i.get s == j.get sep then
      if (j.next sep).atEnd sep then
        splitF s sep f (i.next s) (i.next s) 0 (b.extract s ((i.next s).unoffsetBy (j.next sep)) :: r)
      else splitF s sep f b (i.next s) (j.next sep) r
    else splitF s sep f b ((i.unoffsetBy j).next s) 0 r

theorem splitOnAux_of {s sep : String} : ∀ (f : Nat) (b i j : String.Pos.Raw) (r x : List String),
    splitF s sep f b i j r = some x → String.splitOnAux s sep b i j r = x
  | 0, _, _, _, _, _, h => by simp [splitF] at h
  | f + 1, b, i, j, r, x, h => by
    rw [String.splitOnAux]
    simp only [splitF] at h
    split at h
    · rename_i c; rw [if_pos c]; simpa using h
    rename_i c; rw [if_neg c]
    split at h
    · rename_i c; rw [if_pos c]
      split at h
      · rename_i c; simp only [if_pos c]; exact splitOnAux_of f _ _ _ _ _ h
      · rename_i c; simp only [if_neg c]; exact splitOnAux_of f _ _ _ _ _ h
    · rename_i c; rw [if_neg c]; exact splitOnAux_of f _ _ _ _ _ h

theorem splitOn_of {s sep : String} {x : List String} (f : Nat) (h0 : sep ≠ "")
    (h : splitF s sep f 0 0 0 [] = some x) : s.splitOn sep = x := by
  rw [String.splitOn, if_neg (by simpa using h0)]
  exact splitOnAux_of f _ _ _ _ _ h

/-! ## Days ago -/

theorem all_digits {n : String} (h : n.all Char.isDigit = true) : ∀ c ∈ n.toList, c.isDigit = true := by
  simpa using h

/-- Text that says how long ago starts with a digit, or is `TODAY` or `YESTERDAY`. -/
theorem daysBack?_none {l : String} {c : Char} (h1 : l ≠ "TODAY") (h2 : l ≠ "YESTERDAY")
    (hc : l.toList.head? = some c) (hd : c.isDigit = false) : daysBack? l = none := by
  simp only [daysBack?, beq_iff_eq, h1, h2, if_false]
  rw [List.findSome?_eq_none_iff]
  intro ending _
  simp only [ite_eq_right_iff]
  intro h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨e, hne⟩, hall⟩ := h
  generalize (l.splitOn ending).headD "" = n at e hne hall
  subst e
  cases hn : n.toList with
  | nil =>
    have : n = "" := String.toList_inj.mp (by simpa using hn)
    subst this; simp at hne
  | cons a as =>
    have := all_digits hall a (by rw [hn]; exact List.mem_cons_self)
    simp [String.toList_append, hn] at hc
    subst hc; simp [this] at hd

/-- `3D AGO` and the like, for the 30 days a list covers. -/
theorem daysBack?_small {k : Nat} (h : k < 30) :
    daysBack? (toString (k : Int) ++ "D AGO") = some (k : Int) ∧
      (toString (k : Int) ++ "D AGO").toUpper = toString (k : Int) ++ "D AGO" ∧
      ∃ c, (toString (k : Int) ++ "D AGO").toList.head? = some c ∧ c.isDigit = true := by
  have key : (List.range 30).all (fun k =>
      let s := toString (k : Int); let l := s ++ "D AGO"
      (l != "TODAY") && (l != "YESTERDAY") && (l.toUpper == l)
      && (match splitF l " DAYS AGO" 60 0 0 0 [] with | some (n :: _) => l != n ++ " DAYS AGO" | _ => false)
      && (match splitF l " DAY AGO" 60 0 0 0 [] with | some (n :: _) => l != n ++ " DAY AGO" | _ => false)
      && (match splitF l "D AGO" 60 0 0 0 [] with | some (n :: _) => n == s | _ => false)) = true := by
    decide +kernel
  have := List.all_eq_true.mp key k (List.mem_range.mpr h)
  have small := small_digits (k := k) (by omega)
  simp only [smallOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at small
  obtain ⟨⟨⟨h1, h2⟩, _⟩, h4⟩ := small
  generalize toString (k : Int) = s at this h1 h2 h4 ⊢
  have hs : s ≠ "" := by rintro rfl; simp at h2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := this
  refine ⟨?_, t3, ?_⟩
  · split at t4 <;> try contradiction
    rename_i a1 _ e1
    split at t5 <;> try contradiction
    rename_i a2 _ e2
    split at t6 <;> try contradiction
    rename_i a3 _ e3
    simp only [bne_iff_ne, ne_eq] at t4 t5
    obtain rfl := beq_iff_eq.mp t6
    have he : a3.isEmpty = false := by simpa using hs
    have ha : a3.all Char.isDigit = true := by simpa using h1
    simp only [daysBack?, beq_iff_eq, t1, t2, if_false, List.findSome?_cons,
      splitOn_of 60 (by decide) e1, splitOn_of 60 (by decide) e2, splitOn_of 60 (by decide) e3, List.headD_cons]
    simp [t4, t5, he, ha, toNat!_digits hs h1, h4]
  · cases hl : s.toList with
    | nil => exact absurd hl h2
    | cons a as =>
      exact ⟨a, by simp [String.toList_append, hl], h1 a (by rw [hl]; exact List.mem_cons_self)⟩

theorem today_upper : "TODAY".toUpper = "TODAY" := by decide +kernel

/-- What `days_ago` writes reads back as the days between. -/
theorem days_ago_reads {day now : Int} {s : String} (h : «days_ago» day now = .ok s)
    (h0 : day ≤ now) (h1 : now - 29 ≤ day) :
    daysBack? s.toUpper = some (now - day) ∧ dollarsOf? s.toUpper = none := by
  simp only [«days_ago»] at h
  split at h
  · rename_i e
    simp only [decide_eq_true_eq] at e
    simp only [pure_ok] at h; subst h; subst e
    rw [today_upper]
    exact ⟨by simp [daysBack?], by decide +kernel⟩
  · simp only [bind_ok, pure_ok, chk_ok_iff] at h
    obtain ⟨_, ⟨rfl, _⟩, rfl⟩ := h
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ now - day by omega)
    rw [hk]
    obtain ⟨d1, d2, c, d3, d4⟩ := daysBack?_small (k := k) (by omega)
    rw [d2]
    refine ⟨d1, dollarsOf?_none d3 ?_ ?_ ?_⟩ <;> rintro rfl <;> simp at d4

end Bank.Proof.Text
