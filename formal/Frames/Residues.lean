import Frames.Classification
import Frames.Nineteen
import Frames.OneBasis
import Frames.Twos
import Frames.Fours
import Frames.ThirtyFour

/-! The three fundamental cases g = 1, 2 and 4 when n is 1 modulo 3. -/
namespace Frames
open Fintype
namespace Residues
open Seeds

theorem bySix (m : ℕ) (lo : 4 ≤ m) : Family 2 (6*m+1) :=
  single (w:=6) (Growth.all smallTwelve m lo) f2_7

theorem byNine (m : ℕ) (lo : 4 ≤ m) : Family 2 (9*m+1) :=
  single (w:=9) (allMultiples 18 m (by decide) (by decide) lo
    (by rw [Nat.mul_mod,show 18%2=0 by decide,zero_mul];rfl)) f2_10

theorem fiftyEight : Family 2 58 := by
  have h := Nineteen.master.width (m:=3) (g:=2)
  rw [Nineteen.cardinal] at h
  apply h
  · intro t
    obtain ⟨l,u⟩ := Nineteen.between t
    exact f6tiny _ l (u.trans (by decide))
  · intro z
    rw [show card (Nineteen.A z) = Nineteen.size z from card_fin _]
    unfold Nineteen.size
    split
    · exact f2_13
    · exact f2_10

theorem basis (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 21) : Family 2 (3*k+1) := by
  interval_cases k
  · exact f2_7
  · exact f2_10
  · exact f2_13
  · exact f2_16
  · exact f2_19
  · exact f2_22
  · exact bySix 4 (by decide)
  · exact f2_28
  · exact bySix 5 (by decide)
  · exact f2_34
  · exact bySix 6 (by decide)
  · exact f2_40
  · exact bySix 7 (by decide)
  · exact byNine 5 (by decide)
  · exact bySix 8 (by decide)
  · exact f2_52
  · exact bySix 9 (by decide)
  · exact fiftyEight
  · exact bySix 10 (by decide)
  · exact byNine 7 (by decide)

theorem byThree (k : ℕ) (exclude : k≠1) : Family 2 (3*k+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases zero : k=0
    · subst k; exact ⟨Plan.empty (Fin 1) (Fin 2)⟩
    by_cases small : k ≤ 21
    · exact basis k (by omega) small
    obtain ⟨q,lo,ok,h1,h2⟩ := chooseQ k (by omega)
    obtain ⟨r,s,eq,lr,ur,ns,us⟩ := splitSize k q lo h1 h2
    let _ : NeZero q := ⟨by omega⟩
    let d := Grid.standard q ok
    have grow := (Truncate.master d ur us).width (m:=3) (g:=2)
    rw [Truncate.cardinal] at grow
    rw [eq]
    apply grow
    · intro t
      obtain ⟨l,u⟩ := Truncate.between d t r s
      exact f6tiny _ l u
    · intro z
      rw [show card (Truncate.A q r s z) = Truncate.size q r s z from card_fin _]
      unfold Truncate.size
      split_ifs
      · exact ih q (by omega) (by omega)
      · exact ih r (by omega) (by omega)
      · exact ih s (by omega) ns

theorem twos (n : ℕ) (lo : 7 ≤ n) (cong : n%3=1) : Family 2 n := by
  have d := byThree (n/3) (by omega)
  rwa [show 3*(n/3)+1 = n by omega] at d

theorem fours (n : ℕ) (lo : 4 ≤ n) (cong : n%3=1) : Family 4 n := by
  by_cases sm : n < 13
  · rcases (show n=4 ∨ n=7 ∨ n=10 by omega) with rfl|rfl|rfl
    · exact f4_4
    · exact (ones 7 (by decide)).scale 4 (by decide)
    · exact f4_10
  have d := single (w:=3) (g:=4) (Growth.all smallTwelve (n/3) (by omega)) f4_4
  rwa [show 3*(n/3)+1 = n by omega] at d

end Residues
end Frames
