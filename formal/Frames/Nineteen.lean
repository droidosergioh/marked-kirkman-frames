import Frames.Growth

/-! A five-column transversal design on four symbols with one entry deleted
from the fifth group. It has nineteen points and sixteen blocks. -/
namespace Frames.Nineteen
open Function Fintype
abbrev Row := Fin 4 × Fin 4

def col (p : Row) (i : Fin 5) : Fin 4 :=
  let v := if p.2 = 0 then 0 else if p.2 = 1 then 2 else if p.2 = 2 then 3 else 1
  if i = 4 then p.2 else if i = 0 then p.1 else
  ⟨(p.1.val ^^^ (if i = 1 then p.2.val else if i = 2 then v else p.2.val ^^^ v))%4,
    Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 9000000 in
theorem separate : ∀ i j : Fin 5, i ≠ j → ∀ u v : Row,
    (col u i,col u j) = (col v i,col v j) → u=v := by
  decide +kernel

theorem pair (i j : Fin 5) (ne : i ≠ j) (x y : Fin 4) :
    ∃! t, col t i = x ∧ col t j = y := by
  let f (t : Row) := (col t i,col t j)
  have bij : Bijective f := (bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => separate i j ne _ _ h,rfl⟩
  obtain ⟨t,ht⟩ := bij.surjective (x,y)
  refine ⟨t,Prod.mk.inj ht,?_⟩
  rintro u ⟨hu,hv⟩
  exact bij.injective ((Prod.ext hu hv).trans ht.symm)

def size (i : Fin 5) := if i.val < 4 then 4 else 3
abbrev A (i : Fin 5) := Fin (size i)
abbrev Block (t : Row) := {i : Fin 5 // (col t i).val < size i}

theorem cardinal : card (Sigma A) = 19 := by
  rw [card_sigma]
  have c (z : Fin 5) : card (A z) = size z := card_fin _
  simp [c,Fin.sum_univ_succ,size]

theorem upper (i : Fin 5) : size i ≤ 4 := by unfold size; split <;> omega

def place (t : Row) (i : Block t) : Sigma A :=
  ⟨i.val,⟨(col t i.val).val,i.property⟩⟩

theorem occurrence (t : Row) (x : Sigma A) :
    (∃ i : Block t, place t i = x) ↔ col t x.1 = x.2.castLE (upper x.1) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact Fin.ext rfl
  · rintro h
    rcases x with ⟨i,x⟩
    change col t i = x.castLE _ at h
    have e : (col t i).val = x.val := congrArg Fin.val h
    refine ⟨⟨i,by rw [e]; exact x.isLt⟩,?_⟩
    exact congrArg (Sigma.mk i) (Fin.ext e)

def master : Master A Row where
  W := Block
  place := place
  diff _ _ _ ne eq := ne (Subtype.ext eq)
  blocks := by
    intro x y ne
    simp only [occurrence]
    exact pair _ _ ne _ _

theorem between (t : Row) : 4 ≤ card (Block t) ∧ card (Block t) ≤ 5 := by
  let f : Fin 4 → Block t := fun i =>
    ⟨i.castLE (by decide), by
      have hh : (i.castLE (show 4 ≤ 5 by decide)).val < 4 := i.isLt
      simp only [size,hh,↓reduceIte]
      exact (col t _).isLt⟩
  have inj : Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun z => z.val.val) h)
  exact ⟨(card_fin 4).symm.le.trans (card_le_of_injective f inj),
    (card_le_of_injective _ Subtype.val_injective).trans (card_fin 5).le⟩

end Frames.Nineteen
