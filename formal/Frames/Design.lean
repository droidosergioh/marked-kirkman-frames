import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Ordered triples, incidence and closure of a marked subset. -/
namespace Frames
open Function Fintype

abbrev J := ZMod 3

abbrev Tri (U : Type) := Fin 3 → U

def tri {U : Type} (x y z : U) : Tri U :=
  fun i => if i = 0 then x else if i = 1 then y else z

def Has {U : Type} (b : Tri U) (x : U) : Prop := ∃ i, b i = x

@[simp] theorem has_tri {U : Type} (a b c x : U) :
    Has (tri a b c) x ↔ a = x ∨ b = x ∨ c = x := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> simp [tri] at hi <;> simp [hi]
  · rintro (ha|hb|hc)
    · exact ⟨0,ha⟩
    · exact ⟨1,hb⟩
    · exact ⟨2,hc⟩

/-- The diagonal of the full product is a copy of the ground set. -/
theorem offCard (U : Type) [Fintype U] [DecidableEq U] :
    card {p : U × U // p.1 ≠ p.2} = card U * card U - card U := by
  let e : U ≃ {p : U × U // p.1 = p.2} :=
    { toFun := fun u => ⟨(u,u),rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.property) }
  rw [card_subtype_compl (fun p : U × U => p.1 = p.2), card_prod, ← card_congr e]

variable {U : Type}

def Inside (S : U → Prop) (t : Tri U) : Prop :=
  ∀ x y, x ≠ y → S x → S y → Has t x → Has t y → ∀ i, S (t i)

end Frames
