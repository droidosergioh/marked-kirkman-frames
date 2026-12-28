import Frames.Patterns

/-! Extract the binary information available in each four-point group. -/
namespace Frames.Obstruction
open Fintype Function
abbrev C := Slot P (Fin 2)
abbrev V := Cell P (Fin 2)
def num (x : Bool) : Fin 2 := if x then 1 else 0
def bit (a : Fin 2) : Bool := decide (a=1)
theorem bitNum : ∀ x : Bool, bit (num x)=x := by decide
theorem numBit : ∀ x : Fin 2, num (bit x)=x := by decide
def row (h : P) (a : Bool) : C := (h,num a)

theorem xorRule : ∀ x y z : Bool, (x=false ∨ y=false ∨ z=false) →
    (x=false → y=false → z=false) →
    (x=false → z=false → y=false) →
    (y=false → z=false → x=false) → (x ^^ y) = z := by
  rintro (_|_) (_|_) (_|_) <;> simp

variable {B : Type} {r : B → C} {p : B → Tri V}
variable (d : IsFrame r p)

include d in
theorem atGroup (b : B) (i : P) (hi : (r b).1 ≠ i) : ∃ t, (p b t).2.1 = i := by
  let f : Option (Fin 3) → P := fun t =>
    match t with | none => (r b).1 | some j => (p b j).2.1
  have inj : Injective f := by
    rintro (_|j) (_|k) he
    · rfl
    · exact (d.misses b k he).elim
    · exact (d.misses b j he.symm).elim
    · by_cases eq : j=k
      · rw [eq]
      exact (d.transversal b j k eq he).elim
  have sur := ((bijective_iff_injective_and_card f).mpr ⟨inj,by simp [P]⟩).surjective
  obtain ⟨_|j,h⟩ := sur i
  · exact (hi h).elim
  exact ⟨j,h⟩

noncomputable def index (b : B) (i : P) : Fin 3 :=
  if h : (r b).1 ≠ i then Classical.choose (atGroup d b i h) else 0
noncomputable def point (b : B) (i : P) : V := p b (index d b i)
noncomputable def layer (b : B) (i : P) := (point d b i).1
noncomputable def lab (b : B) (i : P) := bit (point d b i).2.2

theorem occurs (b : B) (i : P) : Has (p b) (point d b i) := ⟨_,rfl⟩

theorem group {b : B} {i : P} (hi : (r b).1 ≠ i) : (point d b i).2.1 = i := by
  rw [point,index,dite_eq_left hi]
  exact Classical.choose_spec (atGroup d b i hi)

theorem equal {b a : B} {i : P} (hi : (r b).1 ≠ i) (hj : (r a).1 ≠ i)
    (x : layer d b i = layer d a i) (y : lab d b i = lab d a i) :
    point d b i = point d a i := by
  have h := congrArg num y
  simp only [lab,numBit] at h
  exact Prod.ext x (Prod.ext ((group d hi).trans (group d hj).symm) h)

theorem unique {b a : B} (hc : r b = r a) {i : P} (hi : (r b).1 ≠ i)
    (x : layer d b i = layer d a i) (y : lab d b i = lab d a i) : b=a := by
  have eq := equal d hi (by rwa [← hc]) x y
  exact d.agree hc (occurs d b i) (eq.symm ▸ occurs d a i)

theorem anyLabel (c : C) (i : P) (ne : c.1 ≠ i) (x u : Bool) :
    ∃ b, r b=c ∧ layer d b i = x ∧ lab d b i = u := by
  obtain ⟨⟨b,t⟩,⟨hc,he⟩,_⟩ := d.partition c (x,i,num u) ne
  change r b = c at hc
  change p b t = (x,i,num u) at he
  have eq := d.oneAt (occurs d b i) (show Has (p b) (x,i,num u) from ⟨t,he⟩)
    (group d (by rwa [hc]))
  exact ⟨b,hc,by rw [layer,eq],by rw [lab,eq];exact bitNum u⟩

theorem differentIndex {b : B} {i j : P} (hi : (r b).1 ≠ i) (hj : (r b).1 ≠ j)
    (ne : i ≠ j) : index d b i ≠ index d b j := by
  intro e
  have h : point d b i = point d b j := congrArg (p b) e
  exact ne ((group d hi).symm.trans ((congrArg (fun z : V => z.2.1) h).trans (group d hj)))

theorem law {b : B} {i j k : P} (u : Valid (r b).1 i j) (v : Valid (r b).1 i k)
    (jk : j ≠ k) : (layer d b i ^^ layer d b j) = layer d b k := by
  have ij' := differentIndex d u.hi u.hj u.ij
  have ik' := differentIndex d v.hi v.hj v.ij
  have jk' := differentIndex d u.hj v.hj jk
  have distinct (a e : P) (h : index d b a ≠ index d b e) : point d b a ≠ point d b e :=
    fun z => d.transversal _ _ _ h (congrArg (fun y : V => y.2.1) z)
  apply xorRule
  · obtain ⟨t,ht⟩ := d.hasMark b
    rcases (show t=index d b i ∨ t=index d b j ∨ t=index d b k by omega)
      with e|e|e <;> subst t
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  · exact fun a c => d.closed b _ _ (distinct _ _ ij') a c
      (occurs d b i) (occurs d b j) (index d b k)
  · exact fun a c => d.closed b _ _ (distinct _ _ ik') a c
      (occurs d b i) (occurs d b k) (index d b j)
  · exact fun a c => d.closed b _ _ (distinct _ _ jk') a c
      (occurs d b j) (occurs d b k) (index d b i)

theorem noThree {a b e : B} (ab : r a = r b) (ae : r a = r e) {i : P} (hi : (r a).1 ≠ i)
    (nab : a ≠ b) (nae : a ≠ e) (nbe : b ≠ e) (x : layer d a i = layer d b i) :
    layer d a i ≠ layer d e i := by
  intro y
  have ne : lab d a i ≠ lab d b i := fun z => nab (unique d ab hi x z)
  rcases bits _ _ (lab d e i) ne with z|z
  · exact nae (unique d ae hi y z.symm)
  exact nbe (unique d (ab.symm.trans ae) (by rwa [← ab]) (x.symm.trans y) z.symm)

end Frames.Obstruction
