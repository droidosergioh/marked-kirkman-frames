import Frames.Small
import Frames.Necessary

/-! Further inflation needs only odd factors and the factor four. -/
namespace Frames

theorem allSix (n : ℕ) (lo : 4 ≤ n) : ExistsFrame 6 n :=
  (Growth.all Seeds.smallSix n lo).exists

theorem allMultiples (g n : ℕ) (pos : 0 < g) (three : 3 ∣ g)
    (lo : 4 ≤ n) (parity : g*(n-1)%2=0) : Family g n := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases odd : g%2=1
    · have h : n%2=1 := by rw [Nat.mul_mod,odd,one_mul] at parity; omega
      let _ : NeZero (g/3) := ⟨by omega⟩
      have d := (Seeds.f3 n (by omega) h).scale (g/3) (by omega)
      rwa [show g/3*3=g by omega] at d
    by_cases evenSix : g%12=6
    · let _ : NeZero (g/6) := ⟨by omega⟩
      have d := (Growth.all Seeds.smallSix n lo).scale (g/6) (by omega)
      rwa [show g/6*6=g by omega] at d
    by_cases evenTwelve : g%24=12
    · let _ : NeZero (g/12) := ⟨by omega⟩
      have d := (Growth.all Seeds.smallTwelve n lo).scale (g/12) (by omega)
      rwa [show g/12*12=g by omega] at d
    have eq : 4*(g/4)=g := by omega
    have even : g/4%2=0 := by omega
    have d := ih (g/4) (by omega) (by omega) (by omega)
      (by rw [Nat.mul_mod,even,zero_mul];rfl)
    rw [← eq]
    exact d.scale 4 (by decide)

theorem uniformSpectrum (g n : ℕ) (pos : 0 < g) (three : 3 ∣ g) (lo : 2 ≤ n) :
    ExistsFrame g n ↔ 4 ≤ n ∧ g*(n-1)%2=0 := by
  let _ : NeZero g := ⟨pos.ne'⟩
  exact ⟨necessary g n lo,fun h => (allMultiples g n pos three h.1 h.2).exists⟩
end Frames
