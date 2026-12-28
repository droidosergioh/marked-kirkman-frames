import Frames.Plan
import Frames.Cyclic

/-! Reflection lemmas for the small, explicitly tabulated ingredients.
A pair (x,y) is stored at bit x*N + y. Topping up the diagonal groups
before comparing with an all-ones mask only credits within-group pairs. -/

namespace Frames.Table
open Cyclic

def full (n a b v : ℕ) : Prop :=
  seen (fun k => k/b*(n*b) + (k/b/a*b+k%b)) (n*a*b) ||| v = (1 <<< (n*a*(n*b))) - 1
instance (n a b v : ℕ) : Decidable (full n a b v) := by unfold full; infer_instance

theorem split {x y u v N : ℕ} (hy : y < N) (hv : v < N)
    (e : x*N+y = u*N+v) : x = u ∧ y = v := by
  have pos : 0 < N := by omega
  constructor
  · have eq := congrArg (· / N) e
    simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hv,Nat.add_zero,
      Nat.mul_comm x N,Nat.mul_comm u N] using eq
  · have eq := congrArg (· % N) e
    simpa only [Nat.mul_comm x N,Nat.mul_comm u N,Nat.mul_add_mod,Nat.mod_eq_of_lt hy,
      Nat.mod_eq_of_lt hv] using eq

theorem combine {u v n b : ℕ} (hu : u < n) (hv : v < b) : u*b+v < n*b := by
  calc
    _ < (u+1)*b := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right b hu

theorem off {n a b v x y : ℕ} (ha : 0 < a) (hb : 0 < b) (e : full n a b v)
    (hx : x < n*a) (hy : y < n*b) (hne : x/a ≠ y/b) : v.testBit (x*(n*b)+y) = true := by
  have hh : (seen (fun k => k/b*(n*b)+(k/b/a*b+k%b)) (n*a*b) ||| v).testBit
      (x*(n*b)+y) = true := by
    rw [e,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (combine hx hy)
  rw [Nat.testBit_or,Bool.or_eq_true] at hh
  rcases hh with h|h
  · obtain ⟨i,hi⟩ := seenHit _ _ _ h
    have hu : i.val/b/a < n :=
      (Nat.div_lt_iff_lt_mul ha).mpr ((Nat.div_lt_iff_lt_mul hb).mpr i.isLt)
    have hv := Nat.mod_lt i.val hb
    have hpair := split (combine hu hv) hy hi
    apply (hne _).elim
    rw [← hpair.1, ← hpair.2,Nat.mul_comm (i.val/b/a) b,Nat.mul_add_div hb,Nat.div_eq_of_lt hv,Nat.add_zero]
  · exact h

def word (c size i : ℕ) : ℕ := ((c >>> (8*i)) % 256) % size
def edge (N u v k : ℕ) : ℕ := seen (fun i => ((u >>> (8*i)) % 256)*N+word v N i) k

theorem edgeHit {N u v k x y : ℕ} (hy : y < N)
    (h : (edge N u v k).testBit (x*N+y) = true) :
    ∃ i : Fin k, ((u >>> (8*i.val)) % 256) = x ∧ word v N i.val = y := by
  obtain ⟨i,hi⟩ := seenHit _ _ _ h
  exact ⟨i,split (Nat.mod_lt _ (show 0<N by omega)) hy hi⟩

def every (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => every P k && P k

theorem everyGet {P : ℕ → Bool} {k : ℕ} (h : every P k = true) (i : Fin k) :
    P i.val = true := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i.val = k
    · exact e.symm ▸ h.2
    exact ih h.1 ⟨i.val, by omega⟩

end Frames.Table
