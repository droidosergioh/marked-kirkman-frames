import Frames.Assembly

/-! Six pairwise orthogonal coordinates. For modulus q coprime to 6,
all the nonzero slope differences have absolute value at most four.
For q=9 write the elements as a+bw, w²=-1, over ZMod 3. -/

namespace Frames
open Fintype Function

structure Grid (V : Type) where
  col : V × V → Fin 6 → V
  separate : ∀ i j : Fin 6, i ≠ j → Injective (fun t => (col t i,col t j))

namespace Grid
variable {V U : Type}

def relabel (d : Grid V) (e : V ≃ U) : Grid U where
  col t i := e (d.col (e.symm t.1,e.symm t.2) i)
  separate := by
    intro i j ne x y h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have hh := @d.separate i j ne (e.symm x.1,e.symm x.2) (e.symm y.1,e.symm y.2)
      (Prod.ext (e.injective a) (e.injective b))
    exact Prod.ext (e.symm.injective (congrArg Prod.fst hh))
      (e.symm.injective (congrArg Prod.snd hh))

theorem pair [Fintype V] (d : Grid V) (i j : Fin 6) (ne : i ≠ j) (x y : V) :
    ∃! t, d.col t i = x ∧ d.col t j = y := by
  let f (t : V × V) := (d.col t i,d.col t j)
  have bij : Bijective f := (bijective_iff_injective_and_card f).mpr ⟨d.separate i j ne,rfl⟩
  obtain ⟨t,ht⟩ := bij.surjective (x,y)
  refine ⟨t,Prod.mk.inj ht,?_⟩
  rintro u ⟨hu,hv⟩
  exact bij.injective ((Prod.ext hu hv).trans ht.symm)

def lines (q : ℕ) (u : ZMod q × ZMod q) (i : Fin 6) : ZMod q :=
  if i.val = 5 then u.2 else u.1 + (i.val : ZMod q)*u.2

theorem line_inj {q : ℕ} (co : Nat.Coprime 6 q) {i j : Fin 6} (lt : i < j)
    (u v : ZMod q × ZMod q) (hi : lines q u i = lines q v i) (hj : lines q u j = lines q v j) :
    u = v := by
  have n5 : i.val ≠ 5 := by omega
  simp [lines,n5] at hi
  have eq : u.2 = v.2 := by
    by_cases h5 : j.val = 5
    · simpa [lines,h5] using hj
    simp [lines,h5] at hj
    have dvd : j.val - i.val ∣ 6*6 := by
      have lo : 1 ≤ j.val - i.val := by omega
      have up : j.val - i.val ≤ 4 := by omega
      interval_cases j.val - i.val <;> decide
    have unit : IsUnit ((↑(j.val-i.val) : ZMod q)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((co.mul_left co).of_dvd_left dvd)
    apply unit.mul_left_cancel
    rw [Nat.cast_sub (by omega),sub_mul,sub_mul]
    simpa only [add_sub_add_left_eq_sub] using congrArg₂ (· - ·) hj hi
  rw [eq] at hi
  exact Prod.ext (add_right_cancel hi) eq

def overRing {q : ℕ} (co : Nat.Coprime 6 q) : Grid (ZMod q) where
  col := lines q
  separate := by
    intro i j ne u v h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact line_inj co lt u v a b
    · exact line_inj co lt u v b a

abbrev Nine := J × J

def nine (t : Nine × Nine) (i : Fin 6) : Nine :=
  let x := t.1
  let y := t.2
  let w := (-y.2,y.1)
  if i = 0 then x else
  if i = 1 then y else
  if i = 2 then x+y else
  if i = 3 then x-y else
  if i = 4 then x+w else x+y+w

theorem linear (x y : Nine × Nine) (i : Fin 6) :
    nine (x-y) i = nine x i - nine y i := by
  ext <;> fin_cases i <;> simp [nine] <;> abel

set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 1500000 in
theorem noKer : ∀ (i j : Fin 6) (a b c d : J), i ≠ j →
    nine ((a,b),(c,d)) i = 0 → nine ((a,b),(c,d)) j = 0 →
    ((a,b),(c,d)) = (0 : Nine × Nine) := by
  decide +kernel

def overNine : Grid Nine where
  col := nine
  separate := by
    intro i j ne u v h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    apply sub_eq_zero.mp
    apply noKer i j (u-v).1.1 (u-v).1.2 (u-v).2.1 (u-v).2.2 ne
    · exact (linear u v i).trans (sub_eq_zero.mpr a)
    · exact (linear u v j).trans (sub_eq_zero.mpr b)

noncomputable def standard (q : ℕ) [NeZero q] (h : q = 9 ∨ q%6 = 1 ∨ q%6 = 5) :
    Grid (Fin q) := by
  by_cases e : q = 9
  · subst q
    exact overNine.relabel (equivOfCardEq (by simp [Nine,J,ZMod.card]))
  have co : Nat.Coprime 6 q := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec]
    rcases h with h|h|h
    · exact (e h).elim
    · rw [h]; decide
    · rw [h]; decide
  exact (overRing co).relabel (equivOfCardEq (by simp [ZMod.card]))

end Grid
end Frames
