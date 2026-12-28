import Frames.Plan
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A group-divisible master design. The group indexed by z has point
set A z, and W t indexes the members of the block indexed by t. -/

namespace Frames
open Fintype Function

structure Master {Z : Type} (A : Z → Type) (T : Type) where
  W : T → Type
  [enum : ∀ t, Fintype (W t)]
  place : ∀ t, W t → Sigma A
  diff : ∀ t i j, i ≠ j → (place t i).1 ≠ (place t j).1
  blocks : ∀ x y : Sigma A, x.1 ≠ y.1 →
    ∃! t, (∃ i, place t i = x) ∧ (∃ j, place t j = y)

attribute [instance] Master.enum
namespace Master
variable {Z T : Type} {A : Z → Type} (d : Master A T)

theorem inj (t : T) : Injective (d.place t) := by
  intro i j h
  by_contra ne
  exact d.diff _ _ _ ne (congrArg Sigma.fst h)

abbrev Ordered (X : Type) := {u : X × X // u.1 ≠ u.2}

def crossPair : (Σ t, Ordered (d.W t)) → Sigma A × Sigma A :=
  fun p => (d.place p.1 p.2.val.1,d.place p.1 p.2.val.2)

theorem crossPairInj : Injective d.crossPair := by
  rintro ⟨t,⟨⟨i,j⟩,ne⟩⟩ ⟨u,⟨⟨a,b⟩,_⟩⟩ h
  change (d.place t i,d.place t j) = (d.place u a,d.place u b) at h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  have eq : t = u := (d.blocks _ _ (d.diff t i j ne)).unique
    ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ ⟨⟨a,ha.symm⟩,⟨b,hb.symm⟩⟩
  subst u
  exact congrArg (Sigma.mk t) (Subtype.ext (Prod.ext (d.inj t ha) (d.inj t hb)))

def withinPair (A : Z → Type) : (Σ z, A z × A z) → Sigma A × Sigma A :=
  fun p => (⟨p.1,p.2.1⟩,⟨p.1,p.2.2⟩)

theorem withinPairInj : Injective (withinPair A) := by
  rintro ⟨z,x,y⟩ ⟨w,u,v⟩ h
  have e : z = w := congrArg (fun p => p.1.1) h
  subst w
  simp [withinPair] at h
  exact congrArg (Sigma.mk z) (Prod.ext h.1 h.2)

theorem pairBijection : Bijective (Sum.elim d.crossPair (withinPair A)) := by
  constructor
  · intro p q eq
    rcases p with p|p <;> rcases q with q|q
    · exact congrArg Sum.inl (d.crossPairInj eq)
    · apply (d.diff _ _ _ p.2.property _).elim
      exact (congrArg (fun z => z.1.1) eq).trans (congrArg (fun z => z.2.1) eq).symm
    · apply (d.diff _ _ _ q.2.property _).elim
      exact (congrArg (fun z => z.1.1) eq.symm).trans (congrArg (fun z => z.2.1) eq.symm).symm
    · exact congrArg Sum.inr (withinPairInj eq)
  · rintro ⟨⟨z,x⟩,⟨w,y⟩⟩
    by_cases e : z = w
    · subst w
      exact ⟨.inr ⟨z,x,y⟩,rfl⟩
    obtain ⟨t,⟨⟨i,hi⟩,⟨j,hj⟩⟩,_⟩ := d.blocks ⟨z,x⟩ ⟨w,y⟩ e
    have ne : i ≠ j := by
      intro he
      subst j
      exact e (congrArg Sigma.fst (hi.symm.trans hj))
    exact ⟨.inl ⟨t,⟨(i,j),ne⟩⟩,Prod.ext hi hj⟩

variable [Fintype T] [Fintype Z] [∀ z, Fintype (A z)]

theorem cardIdentity :
    (∑ t, card (d.W t) ^ 2) + (∑ z, card (A z) ^ 2) =
      card (Sigma A) ^ 2 + (∑ t, card (d.W t)) := by
  classical
  have h := card_congr (Equiv.ofBijective _ d.pairBijection)
  rw [card_sum,card_sigma,card_sigma,card_prod] at h
  have term (t : T) : card (d.W t) ^ 2 = card (Ordered (d.W t)) + card (d.W t) := by
    unfold Ordered
    rw [offCard,pow_two]
    have hn := Nat.le_mul_self (card (d.W t))
    omega
  have he : (∑ t, card (d.W t)^2) =
      (∑ t, card (Ordered (d.W t))) + (∑ t, card (d.W t)) := by
    simp only [term,Finset.sum_add_distrib]
  rw [he,add_right_comm]
  simp only [card_prod,← pow_two] at h
  exact congrArg (· + (∑ t, card (d.W t))) h

end Master
end Frames
