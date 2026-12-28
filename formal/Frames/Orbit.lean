import Frames.Tabulation
import Frames.Multiples

/-! Reflection for translation orbits, with zero or one fixed group.
A block is represented once, and its orbit is developed in the proof. -/
namespace Frames.Orbit
open Fintype Cyclic

abbrev I (q h : ℕ) := ZMod q ⊕ Fin h
abbrev E (q h w : ℕ) := Slot (I q h) (Fin w)

variable {q h a b : ℕ}

def shift (z : ZMod q) : I q h → I q h
  | .inl x => .inl (z + x)
  | .inr u => .inr u

def move (z : ZMod q) (u : E q h a) : E q h a := (shift z u.1,u.2)

def diff : I q h → I q h → ℕ
  | .inl x, .inl y => (y-x).val
  | .inl _, .inr _ => q
  | .inr _, .inl _ => q+1
  | .inr _, .inr _ => 0

def code (x : E q h a) (y : E q h b) : ℕ :=
  (diff x.1 y.1 * a + x.2.val)*b + y.2.val

variable [NeZero q]

theorem width [Subsingleton (Fin h)] (x y : I q h) (ne : x ≠ y) :
    0 < diff x y ∧ diff x y < q + 2*h := by
  have pq := NeZero.pos q
  rcases x with x|x <;> rcases y with y|y
  · have nz : y-x ≠ 0 := sub_ne_zero.mpr (fun e => ne (by rw [e]))
    have n : (y-x).val ≠ 0 := by simpa using nz
    have := (y-x).val_lt
    simp only [diff]; omega
  · have := y.isLt; simp only [diff]; omega
  · have := x.isLt; simp only [diff]; omega
  · exact (ne (congrArg Sum.inr (Subsingleton.elim x y))).elim

theorem translate [Subsingleton (Fin h)] (u v x y : I q h) (ne : x ≠ y)
    (e : diff u v = diff x y) : ∃ z, shift z u = x ∧ shift z v = y := by
  have pos := (width x y ne).1
  rcases u with u|u <;> rcases v with v|v
  · have hu := (v-u).val_lt
    rcases x with x|x <;> rcases y with y|y <;> simp only [diff] at e pos
    · have eq : v-u = y-x := ZMod.val_injective q e
      refine ⟨x-u,by simp [shift],?_⟩
      simp only [shift,Sum.inl.injEq]
      rw [show x-u+v = v-u+x by abel,eq,sub_add_cancel]
    all_goals omega
  · rcases x with x|x <;> rcases y with y|y <;> simp only [diff] at e pos
    · have := (y-x).val_lt; omega
    · exact ⟨x-u,by simp [shift],congrArg Sum.inr (Subsingleton.elim v y)⟩
    all_goals omega
  · rcases x with x|x <;> rcases y with y|y <;> simp only [diff] at e pos
    · have := (y-x).val_lt; omega
    · omega
    · exact ⟨y-v,congrArg Sum.inr (Subsingleton.elim u x),by simp [shift]⟩
    · omega
  · rw [← e] at pos; exact (Nat.not_lt_zero _ pos).elim

theorem decode [Subsingleton (Fin h)] (u : E q h a) (v : E q h b)
    (x : E q h a) (y : E q h b) (ne : x.1 ≠ y.1) (e : code u v = code x y) :
    ∃ z, move z u = x ∧ move z v = y := by
  obtain ⟨e1,e2⟩ := Table.split v.2.isLt y.2.isLt e
  obtain ⟨ed,e3⟩ := Table.split u.2.isLt x.2.isLt e1
  obtain ⟨z,hx,hy⟩ := translate u.1 v.1 x.1 y.1 ne ed
  exact ⟨z,Prod.ext hx (Fin.ext e3),Prod.ext hy (Fin.ext e2)⟩

def full (q h a b t : ℕ) : Prop :=
  ((1 <<< (a*b))-1 ||| t) = (1 <<< ((q+2*h)*a*b))-1
instance (q h a b t : ℕ) : Decidable (full q h a b t) := by unfold full; infer_instance

theorem bit [Subsingleton (Fin h)] {t : ℕ} (x : E q h a) (y : E q h b)
    (ne : x.1 ≠ y.1) (e : full q h a b t) : t.testBit (code x y) = true := by
  obtain ⟨lo,hi⟩ := width x.1 y.1 ne
  have lower : a*b ≤ code x y := by
    have ha := Nat.mul_le_mul_right a lo
    change 1 * a ≤ _ at ha
    rw [one_mul] at ha
    exact (Nat.mul_le_mul_right b (ha.trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
  have upper : code x y < (q+2*h)*a*b := Table.combine (Table.combine hi x.2.isLt) y.2.isLt
  have he := congrArg (fun z : ℕ => z.testBit (code x y)) e
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true upper,decide_eq_false (not_lt.mpr lower),Bool.false_or] at he
  exact he

def read (q h w : ℕ) [NeZero w] (u i : ℕ) : E q h w :=
  let v := ((u >>> (9*i)) % 512)
  let r := v/w
  (if l : r < h then .inr ⟨r,l⟩ else .inl ↑(r-h),⟨v%w,Nat.mod_lt _ (NeZero.pos _)⟩)

def edges (q h a b : ℕ) [NeZero a] [NeZero b] (u v k : ℕ) :=
  seen (fun i => code (read q h a u i) (read q h b v i)) k

theorem hit [Subsingleton (Fin h)] [NeZero a] [NeZero b] {k u v : ℕ}
    (x : E q h a) (y : E q h b) (ne : x.1 ≠ y.1)
    (e : (edges q h a b u v k).testBit (code x y) = true) :
    ∃ i : Fin k, ∃ z, move z (read q h a u i.val) = x ∧ move z (read q h b v i.val) = y := by
  obtain ⟨i,hi⟩ := seenHit _ _ _ e
  exact ⟨i,decode _ _ x y ne hi⟩

end Frames.Orbit
