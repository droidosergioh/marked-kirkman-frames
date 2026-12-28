import Frames.Exception
import Frames.Residues
import Frames.PaintData

/-! The complete, nondegenerate existence spectrum. -/
namespace Frames
open Fintype

theorem palettes (t : ℕ) (lo : 2 ≤ t) :
    ∃ (A : Type) (_ : Fintype A), card A=t ∧ Nonempty (Palette A) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases sm : t ≤ 3
    · interval_cases t
      · exact ⟨Fin 2,inferInstance,card_fin 2,⟨Paint.table2⟩⟩
      · exact ⟨Fin 3,inferInstance,card_fin 3,⟨Paint.table3⟩⟩
    obtain ⟨A,_,size,⟨d⟩⟩ := ih (t-2) (by omega) (by omega)
    exact ⟨A ⊕ Fin 2,inferInstance,by rw [card_sum,size,card_fin];omega,⟨d.stack Paint.table2⟩⟩

theorem colored (t : ℕ) (lo : 2 ≤ t) (modulus : t%6=1 ∨ t%6=5) : Family (2*t) 4 := by
  obtain ⟨_,_,size,⟨d⟩⟩ := palettes t lo
  let _ : NeZero t := ⟨by omega⟩
  apply d.produce size
  unfold Nat.Coprime
  rw [Nat.gcd_rec]
  rcases modulus with e|e <;> rw [e] <;> decide

theorem remaining (g n : ℕ) (pos : 0 < g) (non : ¬3 ∣ g) (lo : 4 ≤ n)
    (cong : n%3=1) (parity : g*(n-1)%2=0) (ex : g ≠ 2 ∨ n ≠ 4) :
    Family g n := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases odd : g%2=1
    · have h : n%6=1 := by rw [Nat.mul_mod,odd,one_mul] at parity; omega
      let _ : NeZero g := ⟨pos.ne'⟩
      simpa only [mul_one] using (Residues.ones n h).scale g (Or.inr odd)
    by_cases twice : g%4=2
    · by_cases four : n=4
      · subst n
        have d := colored (g/2) (by omega) (by omega)
        rwa [show 2*(g/2)=g by omega] at d
      let _ : NeZero (g/2) := ⟨by omega⟩
      have d := (Residues.twos n (by omega) cong).scale (g/2) (by omega)
      rwa [show g/2*2=g by omega] at d
    by_cases timesFour : g%8=4
    · let _ : NeZero (g/4) := ⟨by omega⟩
      have d := (Residues.fours n lo cong).scale (g/4) (by omega)
      rwa [show g/4*4=g by omega] at d
    by_cases eight : g=8 ∧ n=4
    · obtain ⟨rfl,rfl⟩ := eight
      exact Seeds.f8_4
    have even : g/4%2=0 := by omega
    have d := ih (g/4) (by omega) (by omega) (by omega)
      (by rw [Nat.mul_mod,even,zero_mul];rfl) (by omega)
    have h := d.scale 4 (by decide)
    rwa [show 4*(g/4)=g by omega] at h

theorem sufficient (g n : ℕ) (pos : 0 < g) (lo : 4 ≤ n)
    (div : 6 ∣ g*(n-1)) (ex : g ≠ 2 ∨ n ≠ 4) : Family g n := by
  have par : g*(n-1)%2=0 := by omega
  by_cases three : 3 ∣ g
  · exact allMultiples g n pos three lo par
  have d3 : 3 ∣ g*(n-1) := by omega
  have := (Nat.prime_three.dvd_mul.mp d3).resolve_left three
  exact remaining g n pos three lo (by omega) par ex

/-- A Kirkman frame of type (2g)^n containing a 3-GDD of type g^n exists
exactly under the arithmetic conditions, except at (g,n)=(2,4). -/
theorem completeSpectrum (g n : ℕ) (pos : 0 < g) (groups : 2 ≤ n) :
    ExistsFrame g n ↔ 4 ≤ n ∧ 6 ∣ g*(n-1) ∧ (g ≠ 2 ∨ n ≠ 4) := by
  let _ : NeZero g := ⟨pos.ne'⟩
  constructor
  · intro h
    obtain ⟨lo,div⟩ := divisible g n groups h
    refine ⟨lo,div,?_⟩
    by_cases two : g=2
    · subst g
      exact Or.inr (by rintro rfl; exact noTwoFour h)
    exact Or.inl two
  · rintro ⟨a,b,c⟩
    exact (sufficient g n pos a b c).exists

end Frames
