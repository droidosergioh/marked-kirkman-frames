import Frames.FromStarter
import Frames.Exact

/-! A generator for the subgroup of order g. This version does not require
the group size or number of groups to be odd. -/
namespace Frames
open Fintype Function

def Family (g n : ℕ) := Nonempty (Plan (Fin n) (Fin g))

theorem Plan.asFamily {I G : Type} [Fintype I] [Fintype G] {g n : ℕ}
    (d : Plan I G) (hg : card G = g) (hn : card I = n) : Family g n :=
  ⟨d.reindex (equivOfCardEq (by rw [hn,card_fin])) (equivOfCardEq (by rw [hg,card_fin]))⟩

namespace Multiple
open Cyclic

abbrev M (g n : ℕ) := ZMod (g*n)

theorem reduce (g n k : ℕ) :
    (↑(n*(k%g)) : M g n) = ↑(n*k) := by
  calc
    _ = ↑(n*(k%g) + g*n*(k/g)) := by
      rw [Nat.cast_add,Nat.cast_mul (g*n),ZMod.natCast_self,zero_mul,add_zero]
    _ = _ := by
      congr 1
      rw [mul_comm g n,mul_assoc n g,← mul_add,Nat.mod_add_div]

def mul (g n : ℕ) [NeZero g] : ZMod g →+ M g n where
  toFun j := ↑(n*j.val)
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add,reduce g n,mul_add,Nat.cast_add]

theorem decompose (g n : ℕ) [NeZero g] [NeZero n] (x : M g n) :
    ∃ (i : Fin n) (j : ZMod g), x = ↑i.val + mul g n j := by
  refine ⟨⟨x.val%n,Nat.mod_lt _ (NeZero.pos n)⟩,↑(x.val/n),?_⟩
  change x = ↑(x.val%n) + ↑(n*(↑(x.val/n) : ZMod g).val)
  rw [ZMod.val_natCast,reduce,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

abbrev good (g n l : ℕ) := valid l (g*n) (seen (fun k => n*k) g)

theorem hit {g n v : ℕ} [NeZero g] [NeZero n]
    (e : fullBits (g*n) (seen (fun k => n*k) g) v)
    (x : M g n) (hx : ¬ ∃ j, x = mul g n j) : v.testBit x.val = true := by
  have full : (seen (fun k => n*k) g ||| v).testBit x.val = true := by
    rw [e,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true x.val_lt
  rw [Nat.testBit_or,Bool.or_eq_true] at full
  rcases full with a|b
  · obtain ⟨i,hi⟩ := seenHit _ _ _ a
    apply (hx _).elim
    refine ⟨↑i.val,?_⟩
    change x = ↑(n*(↑i.val : ZMod g).val)
    rw [ZMod.val_natCast,reduce,hi,ZMod.natCast_zmod_val]
  · exact b

theorem certify {g n l : ℕ} [NeZero g] [NeZero n] {c : Columns} (ok : good g n l c)
    (eq : 6*l+g = g*n) : Family g n := by
  let d := relative (mul g n) (fun h x => hit h x) ok
  let f : Slot (Fin n) (ZMod g) → M g n := fun z => ↑z.1.val + mul g n z.2
  have bf : Bijective f := by
    refine (bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩
    · intro x
      obtain ⟨i,j,hj⟩ := decompose g n x
      exact ⟨(i,j),hj.symm⟩
    · simp [Slot,M,ZMod.card,mul_comm]
  let e := Equiv.ofBijective f bf
  have far (x y : Slot (Fin n) (ZMod g)) (ne : x.1 ≠ y.1) :
      ¬ ∃ j, f x - f y = mul g n j := by
    rintro ⟨j,hj⟩
    have eq1 : f x = f (y.1,y.2+j) := by
      change f x = ↑y.1.val + mul g n (y.2+j)
      rw [map_add,← add_assoc,← hj]
      exact (add_sub_cancel _ _).symm
    have eq2 := congrArg Prod.fst (bf.injective eq1)
    exact ne eq2
  obtain ⟨p⟩ := d.frame e (by rw [ZMod.card,ZMod.card];exact eq) far
  exact p.asFamily (ZMod.card g) (card_fin n)

end Multiple

theorem Cyclic.certifyFrame {l : ℕ} {c : Cyclic.Columns} (ok : Cyclic.good l c) :
    F3 (2*l+1) := by
  obtain ⟨d⟩ := Multiple.certify (g:=3) (n:=2*l+1) (l:=l) ok (by omega)
  exact ⟨d.reindex (Equiv.refl _) (equivOfCardEq (by simp [J,ZMod.card]))⟩

end Frames
