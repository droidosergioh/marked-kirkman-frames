import Frames.Design

namespace Frames.Cyclic

def seen (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => seen f k ||| (1 <<< f k)

theorem seenHit (f : ℕ → ℕ) (k u : ℕ) (hz : (seen f k).testBit u = true) :
    ∃ i : Fin k, f i.val = u := by
  induction k with
  | zero => simp [seen] at hz
  | succ k ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true] at hz
    rcases hz with hp|hq
    · obtain ⟨i,hi⟩ := ih hp
      exact ⟨i.castSucc,hi⟩
    · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at hq
      exact ⟨Fin.last k,of_decide_eq_true hq⟩

end Frames.Cyclic
