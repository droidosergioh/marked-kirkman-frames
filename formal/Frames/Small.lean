import Frames.Fifteen
import Frames.Growth
import Frames.Starters
import Frames.Seeds
import Frames.Orbits
import Frames.Fourteen
import Frames.Eighteen
import Frames.TwentyThree

/-! The two intervals of consecutive group counts. -/
namespace Frames
open Fintype
namespace Seeds

theorem f6tiny (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 6) : Family 6 n := by
  obtain ⟨d⟩ := Basis.largerGroups n lo hi
  exact d.asFamily (by simp [D6,J,ZMod.card]) (card_fin n)

theorem smallSix (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 23) :
    Family 6 n := by
  have f4 := f6tiny 4 (by decide) (by decide)
  have f5 := f6tiny 5 (by decide) (by decide)
  have f6 := f6tiny 6 (by decide) (by decide)
  interval_cases n
  · exact f4
  · exact f5
  · exact f6
  · exact f6_7
  · exact f6_8
  · exact f6_9
  · exact f6_10
  · exact f6_11
  · exact f6_12
  · exact f4.triple f4
  · exact f6_14
  · exact f6_15
  · exact Family.columns (q:=4) (a:=0) (by decide) (by decide) f4 f4
  · exact Family.columns (q:=4) (a:=1) (by decide) (by decide) f4 f5
  · exact f6_18
  · exact f6.triple f4
  · exact Family.columns (q:=5) (a:=0) (by decide) (by decide) f4 f5
  · exact Family.columns (q:=5) (a:=1) (by decide) (by decide) f4 f6
  · exact f6_7.triple f4
  · exact f6_23

end Seeds

namespace Residues
theorem ones (n : ℕ) (odd : n%6=1) : Family 1 n := by
  let k := n/6
  have eq : n=6*k+1 := by unfold k;omega
  have early (i : ℕ) (l : i ≤ 3) : Family 1 (6*i+1) := by
    obtain ⟨d⟩ := One.small i l
    exact d.asFamily (by simp) (card_fin _)
  rw [eq]
  by_cases sm : k ≤ 3
  · exact early k sm
  exact single (w:=6) (g:=1) (Growth.all Seeds.smallSix k (by omega)) (early 1 (by decide))
end Residues

namespace Seeds
open Residues

theorem toThree {n : ℕ} (u : F3 n) : Family 3 n := by
  obtain ⟨d⟩ := u
  exact d.asFamily (by simp [J,ZMod.card]) (card_fin n)

theorem fromOne {n : ℕ} (h : n%6=1) : Family 3 n := (ones n h).scale 3 (by decide)

theorem thirtyNine : Family 3 39 := by
  have h := Nineteen.master.width (m:=2) (g:=3)
  rw [Nineteen.cardinal] at h
  apply h
  · intro t
    obtain ⟨l,u⟩ := Nineteen.between t
    exact f6tiny _ l (u.trans (by decide))
  · intro z
    rw [show card (Nineteen.A z) = Nineteen.size z from card_fin _]
    unfold Nineteen.size
    split
    · exact toThree Basis.frame3_9
    · exact fromOne (by decide)

theorem smallThree (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 21) : Family 3 (2*k+1) := by
  have f5 := toThree Basis.frame3_5
  have f7 : Family 3 7 := fromOne (by decide)
  interval_cases k
  · exact f5
  · exact f7
  · exact toThree Basis.frame3_9
  · exact toThree Basis.frame3_11
  · exact fromOne (by decide)
  · exact toThree Basis.frame3_15
  · exact single (w:=4) f12_4 f5
  · exact fromOne (by decide)
  · exact single (w:=4) (f5.scale 4 (by decide)) f5
  · exact toThree Basis.frame3_23
  · exact fromOne (by decide)
  · exact toThree Basis.frame3_27
  · exact single (w:=4) (f7.scale 4 (by decide)) f5
  · exact fromOne (by decide)
  · exact single (w:=4) f12_8 f5
  · exact f5.fiveColumns f7
  · exact fromOne (by decide)
  · exact thirtyNine
  · exact single (w:=4) f12_10 f5
  · exact fromOne (by decide)

theorem f3 (n : ℕ) (lo : 5 ≤ n) (odd : n%2=1) : Family 3 n := by
  apply toThree
  refine oddPlans ?_ n lo odd
  intro i l u
  obtain ⟨d⟩ := smallThree i l u
  exact ⟨d.reindex (Equiv.refl _) (equivOfCardEq (by simp [J,ZMod.card]))⟩

theorem odd12 (n : ℕ) (lo : 5 ≤ n) (odd : n%2=1) : Family 12 n :=
  (f3 n lo odd).scale 4 (by decide)

theorem smallTwelve (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 23) : Family 12 n := by
  have f5 := odd12 5 (by decide) (by decide)
  have f7 := odd12 7 (by decide) (by decide)
  by_cases odd : n%2=1
  · exact odd12 _ (by omega) odd
  interval_cases n <;> try omega
  · exact f12_4
  · exact f12_6
  · exact f12_8
  · exact f12_10
  · exact f12_12
  · exact f12_14
  · exact Family.columns (q:=4) (a:=0) (by decide) (by decide) f12_4 f12_4
  · exact f12_18
  · exact Family.columns (q:=5) (a:=0) (by decide) (by decide) f12_4 f5
  · exact f7.triple f12_4

end Seeds
theorem Family.exists {g n : ℕ} (h : Family g n) : ExistsFrame g n := by
  obtain ⟨d⟩ := h
  exact d.existsFrame (card_fin n) (card_fin g)

theorem allTwelve (n : ℕ) (lo : 4 ≤ n) : ExistsFrame 12 n :=
  (Growth.all Seeds.smallTwelve n lo).exists

end Frames
