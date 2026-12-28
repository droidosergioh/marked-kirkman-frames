import Frames.Design

/-! A counting formulation of frames. A slot labels both a partial class
and two points, one marked and one unmarked. The first coordinate of the
slot is the group. The two coverage axioms are one-sided for convenience
in assembling designs. The exact block count forces uniqueness. -/

namespace Frames
open Function Fintype

abbrev D6 := Bool × J
abbrev Slot (I G : Type) := I × G
abbrev Cell (I G : Type) := Bool × Slot I G

def MarkedTriple {V : Type} (mark : V → Prop) (t : Tri V) : Prop :=
  ∀ i j k, i ≠ j → mark (t i) → mark (t j) → mark (t k)

theorem MarkedTriple.inside {V : Type} {mark : V → Prop} {t : Tri V}
    (h : MarkedTriple mark t) : Inside mark t := by
  rintro _ _ hxy hx hy ⟨i,rfl⟩ ⟨j,rfl⟩ k
  exact h i j k (fun e => hxy (congrArg t e)) hx hy

structure Plan (I G : Type) [Fintype I] [Fintype G] where
  B : Type
  [enum : Fintype B]
  r : B → Slot I G
  p : B → Tri (Cell I G)
  num : card B * 3 + 2 * card G ^ 2 * card I = 2 * card G ^ 2 * card I ^ 2
  mark : ∀ b, MarkedTriple (fun x => x.1 = false) (p b)
  points : ∀ (c : Slot I G) (x : Cell I G), c.1 ≠ x.2.1 →
    ∃ b i, r b = c ∧ p b i = x
  pairs : ∀ x y : Cell I G, x.2.1 ≠ y.2.1 → ∃ b i j, p b i = x ∧ p b j = y

attribute [instance] Plan.enum

def F3 (n : ℕ) := Nonempty (Plan (Fin n) J)
def F6 (n : ℕ) := Nonempty (Plan (Fin n) D6)

namespace Plan
variable {I G K L : Type} [Fintype I] [Fintype G] [Fintype K] [Fintype L]

def reindex (d : Plan I G) (f : I ≃ K) (g : G ≃ L) : Plan K L where
  B := d.B
  r b := (f (d.r b).1,g (d.r b).2)
  p b t := ((d.p b t).1,f (d.p b t).2.1,g (d.p b t).2.2)
  num := by rw [← card_congr f,← card_congr g]; exact d.num
  mark b := d.mark b
  points := by
    rintro ⟨i,x⟩ ⟨a,j,y⟩ ne
    obtain ⟨b,t,hr,hp⟩ := d.points (f.symm i,g.symm x) (a,f.symm j,g.symm y)
      (fun e => ne (f.symm.injective e))
    exact ⟨b,t,by simp [hr],by simp [hp]⟩
  pairs := by
    rintro ⟨a,i,x⟩ ⟨b,j,y⟩ ne
    obtain ⟨w,t,u,ht,hu⟩ := d.pairs (a,f.symm i,g.symm x) (b,f.symm j,g.symm y)
      (fun e => ne (f.symm.injective e))
    exact ⟨w,t,u,by simp [ht],by simp [hu]⟩

noncomputable def toGroups {n : ℕ} (d : Plan (Fin n) G) (I : Type) [Fintype I]
    (sz : n = card I) : Plan I G :=
  d.reindex (equivOfCardEq ((card_fin n).trans sz)) (Equiv.refl G)

theorem toF3 {n : ℕ} (d : Plan I J) (sz : card I = n) : F3 n :=
  ⟨d.reindex (equivOfCardEq (sz.trans (card_fin n).symm)) (Equiv.refl J)⟩

theorem toF6 {n : ℕ} (d : Plan I D6) (sz : card I = n) : F6 n :=
  ⟨d.reindex (equivOfCardEq (sz.trans (card_fin n).symm)) (Equiv.refl D6)⟩

noncomputable def empty (I G : Type) [Fintype I] [Fintype G] [Unique I] :
    Plan I G where
  B := Fin 0
  r b := Fin.elim0 b
  p b := Fin.elim0 b
  num := by simp
  mark b := Fin.elim0 b
  points _ _ h := (h (Subsingleton.elim _ _)).elim
  pairs _ _ h := (h (Subsingleton.elim _ _)).elim

end Plan
end Frames
