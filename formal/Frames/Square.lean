import Frames.Multiples
import Frames.Grid

/-! A transversal design of width four. The last column indexes the parallel
classes of a resolvable TD(3,q). -/
namespace Frames
open Fintype Function

structure Square (V : Type) where
  col : V × V → Fin 4 → V
  separate : ∀ i j : Fin 4, i ≠ j → Injective (fun t => (col t i,col t j))

namespace Square
variable {V U : Type}

def relabel (d : Square V) (e : V ≃ U) : Square U where
  col t i := e (d.col (e.symm t.1,e.symm t.2) i)
  separate := by
    intro i j ne x y h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have hh := @d.separate i j ne (e.symm x.1,e.symm x.2) (e.symm y.1,e.symm y.2)
      (Prod.ext (e.injective a) (e.injective b))
    exact Prod.ext (e.symm.injective (congrArg Prod.fst hh))
      (e.symm.injective (congrArg Prod.snd hh))

theorem pair [Fintype V] (d : Square V) (i j : Fin 4) (ne : i ≠ j) (x y : V) :
    ∃! t, d.col t i = x ∧ d.col t j = y := by
  let f (t : V × V) := (d.col t i,d.col t j)
  have bij : Bijective f := (bijective_iff_injective_and_card f).mpr ⟨d.separate i j ne,rfl⟩
  obtain ⟨t,ht⟩ := bij.surjective (x,y)
  refine ⟨t,Prod.mk.inj ht,?_⟩
  rintro u ⟨hu,hv⟩
  exact bij.injective ((Prod.ext hu hv).trans ht.symm)

def lines (q : ℕ) (u : ZMod q × ZMod q) (i : Fin 4) : ZMod q :=
  if i.val = 3 then u.2 else u.1 + (i.val : ZMod q)*u.2

theorem line_inj {q : ℕ} (co : Nat.Coprime 2 q) {i j : Fin 4} (lt : i < j)
    (u v : ZMod q × ZMod q) (hi : lines q u i = lines q v i) (hj : lines q u j = lines q v j) :
    u = v := by
  have n5 : i.val ≠ 3 := by omega
  simp [lines,n5] at hi
  have eq : u.2 = v.2 := by
    by_cases h5 : j.val = 3
    · simpa [lines,h5] using hj
    simp [lines,h5] at hj
    have dvd : j.val - i.val ∣ 2 := by
      have lo : 1 ≤ j.val - i.val := by omega
      have up : j.val - i.val ≤ 2 := by omega
      interval_cases j.val - i.val <;> decide
    have unit : IsUnit ((↑(j.val-i.val) : ZMod q)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (co.of_dvd_left dvd)
    apply unit.mul_left_cancel
    rw [Nat.cast_sub (by omega),sub_mul,sub_mul]
    simpa only [add_sub_add_left_eq_sub] using congrArg₂ (· - ·) hj hi
  rw [eq] at hi
  exact Prod.ext (add_right_cancel hi) eq

def overRing {q : ℕ} (co : Nat.Coprime 2 q) : Square (ZMod q) where
  col := lines q
  separate := by
    intro i j ne u v h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact line_inj co lt u v a b
    · exact line_inj co lt u v b a

def orderFour (p : Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
  let v := if p.2 = 0 then 0 else if p.2 = 1 then 2 else if p.2 = 2 then 3 else 1
  if i = 3 then p.2 else if i = 0 then p.1 else
  ⟨(p.1.val ^^^ (if i = 1 then p.2.val else v))%4, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 6000000 in
theorem fourInjective : ∀ i j : Fin 4, i ≠ j → ∀ u v : Fin 4 × Fin 4,
    (orderFour u i,orderFour u j) = (orderFour v i,orderFour v j) → u=v := by
  decide +kernel

def four : Square (Fin 4) where
  col := orderFour
  separate := fun i j ne _ _ h => fourInjective i j ne _ _ h

noncomputable def standard (q : ℕ) [NeZero q] (ok : q=4 ∨ q%2=1) : Square (Fin q) := Classical.choice (by
  rcases ok with rfl|e
  · exact ⟨four⟩
  · have h : Nat.Coprime 2 q := by
      rw [Nat.coprime_comm,Nat.coprime_two_right]
      exact Nat.odd_iff.mpr e
    exact ⟨(overRing h).relabel (equivOfCardEq (by rw [ZMod.card,card_fin]))⟩)

end Square
end Frames
