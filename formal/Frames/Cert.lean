import Frames.Cyclic
import Frames.Plan

/-! The certificate consists of five columns. Each field is packed little endian
in ten-bit words. Verification uses only reduction in the Lean kernel. -/

namespace Frames

/-- An orbit certificate. The image of h is the forbidden subgroup.
For singletons we use the zero map. -/
structure Relative (l k : ℕ) (G : Type) [AddCommGroup G] where
  h : ZMod k →+ G
  s : Fin (3*l) → G
  t : Fin (3*l) → G
  triple : Fin l → Tri G
  endpoints : ∀ x : G, (¬ ∃ j, x = h j) → ∃ i, s i = x ∨ t i = x
  upper : ∀ x : G, (¬ ∃ j, x = h j) →
    (∃ i, s i + t i = x) ∨ ∃ i, Has (triple i) x
  lowerDiff : ∀ x : G, (¬ ∃ j, x = h j) →
    ∃ i, s i - t i = x ∨ t i - s i = x
  upperDiff : ∀ x : G, (¬ ∃ j, x = h j) →
    ∃ i j k, triple i j - triple i k = x

def F1 (n : ℕ) := Nonempty (Plan (Fin n) Unit)

namespace Cyclic
structure Columns where
  s : ℕ
  t : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def get (n column i : ℕ) : ZMod n := ↑((column >>> (i*10)) % 1024)

def mask {n : ℕ} (size : ℕ) (f : ℕ → ZMod n) : ℕ :=
  seen (fun i => (f i).val) size

theorem maskHit {n size : ℕ} [NeZero n] {f : ℕ → ZMod n} (x : ZMod n)
    (hx : (mask size f).testBit x.val = true) : ∃ i : Fin size, f i.val = x := by
  obtain ⟨i,hi⟩ := seenHit _ _ _ hx
  exact ⟨i,ZMod.val_injective _ hi⟩

def fullBits (n exceptions v : ℕ) : Prop :=
  exceptions ||| v = (1 <<< n) - 1

instance (n e v : ℕ) : Decidable (fullBits n e v) := by
  unfold fullBits
  infer_instance

def valid (l n e : ℕ) (c : Columns) : Prop :=
  let s := get n c.s
  let t := get n c.t
  let x := get n c.a
  let y := get n c.b
  let z := get n c.c
  fullBits n e (mask (3*l) s ||| mask (3*l) t) ∧
  fullBits n e (mask (3*l) (s+t) ||| mask l x ||| mask l y ||| mask l z) ∧
  fullBits n e (mask (3*l) (s-t) ||| mask (3*l) (t-s)) ∧
  fullBits n e (mask l (x-y) ||| mask l (y-x) |||
    mask l (x-z) ||| mask l (z-x) ||| mask l (y-z) ||| mask l (z-y))

instance (l n e : ℕ) (c : Columns) : Decidable (valid l n e c) := by
  unfold valid
  dsimp only
  infer_instance

def relative {l n e k : ℕ} [NeZero n] {c : Columns} (h : ZMod k →+ ZMod n)
    (extract : ∀ {v : ℕ}, fullBits n e v → ∀ x : ZMod n, (¬ ∃ j, x = h j) →
      v.testBit x.val = true) (ok : valid l n e c) : Relative l k (ZMod n) where
  h := h
  s i := get n c.s i
  t i := get n c.t i
  triple i := tri (get n c.a i) (get n c.b i) (get n c.c i)
  endpoints := by
    intro x hx
    have hh := extract ok.1 x hx
    rw [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with a|b
    · obtain ⟨i,hi⟩ := maskHit x a
      exact ⟨i,Or.inl hi⟩
    · obtain ⟨i,hi⟩ := maskHit x b
      exact ⟨i,Or.inr hi⟩
  upper := by
    intro x hx
    have hh := extract ok.2.1 x hx
    simp only [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with ((a|b)|c)|d
    · exact Or.inl (maskHit x a)
    · obtain ⟨i,hi⟩ := maskHit x b
      exact Or.inr ⟨i,0,hi⟩
    · obtain ⟨i,hi⟩ := maskHit x c
      exact Or.inr ⟨i,1,hi⟩
    · obtain ⟨i,hi⟩ := maskHit x d
      exact Or.inr ⟨i,2,hi⟩
  lowerDiff := by
    intro x hx
    have hh := extract ok.2.2.1 x hx
    rw [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with a|b
    · obtain ⟨i,hi⟩ := maskHit x a
      exact ⟨i,Or.inl hi⟩
    · obtain ⟨i,hi⟩ := maskHit x b
      exact ⟨i,Or.inr hi⟩
  upperDiff := by
    intro x hx
    have hh := extract ok.2.2.2 x hx
    simp only [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with ((((a|b)|c)|d)|e)|f
    · obtain ⟨i,hi⟩ := maskHit x a
      exact ⟨i,0,1,hi⟩
    · obtain ⟨i,hi⟩ := maskHit x b
      exact ⟨i,1,0,hi⟩
    · obtain ⟨i,hi⟩ := maskHit x c
      exact ⟨i,0,2,hi⟩
    · obtain ⟨i,hi⟩ := maskHit x d
      exact ⟨i,2,0,hi⟩
    · obtain ⟨i,hi⟩ := maskHit x e
      exact ⟨i,1,2,hi⟩
    · obtain ⟨i,hi⟩ := maskHit x f
      exact ⟨i,2,1,hi⟩

abbrev good (l : ℕ) := valid l (3*(2*l+1)) (seen (fun k => (2*l+1)*k) 3)
abbrev oneGood (l : ℕ) := valid l (6*l+1) 1

def zeroSeed {l : ℕ} {c : Columns} (ok : oneGood l c) : Relative l 3 (ZMod (6*l+1)) := by
  refine relative 0 ?_ ok
  intro v hv x hx
  have full : (1 ||| v).testBit x.val = true := by
    rw [hv,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true x.val_lt
  rw [Nat.testBit_or,Bool.or_eq_true] at full
  rcases full with a|b
  · have eq : x.val = 0 := by
      change Nat.testBit (2^0) x.val = true at a
      rw [Nat.testBit_two_pow] at a
      exact (of_decide_eq_true a).symm
    exact (hx ⟨0,ZMod.val_injective _ (by simpa using eq)⟩).elim
  · exact b

end Cyclic
end Frames
