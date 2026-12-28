import Frames.FourLocal

/-! No frame of type (2;4)^4. -/
namespace Frames
namespace Obstruction
open scoped Classical
variable {B : Type} {r : B → C} {p : B → Tri V}
variable (d : IsFrame r p) {h i j k l : P} {a b : B}

theorem distinctLayer (u : Valid (r a).1 i j) (e : r a = r b) (ab : a ≠ b)
    (x : layer d a i = layer d b i) : layer d a j ≠ layer d b j := by
  intro y
  obtain ⟨k,hk,ik,jk⟩ := avoid (r a).1 i j
  have v : Valid (r a).1 i k := ⟨u.hi,hk,ik⟩
  obtain ⟨c,hc,mc,_⟩ := anyLabel d (r a) i u.hi (!(layer d a i)) false
  have ac : a ≠ c := by
    rintro rfl
    simp at mc
  have bc : b ≠ c := by
    rintro rfl
    rw [← x] at mc
    simp at mc
  have nx := noThree d e hc.symm u.hi ab ac bc x
  have ny := noThree d e hc.symm u.hj ab ac bc y
  have xk : layer d a k = layer d b k := by
    rw [← law d u v jk,← law d (by rwa [← e] : Valid (r b).1 i j)
      (by rwa [← e] : Valid (r b).1 i k) jk,x,y]
  have z : ∀ w x y z : Bool, w ≠ x → y ≠ z → (w ^^ y) = (x ^^ z) := by decide
  apply noThree d e hc.symm hk ab ac bc xk
  rw [← law d u v jk,← law d (by rwa [hc] : Valid (r c).1 i j)
      (by rwa [hc] : Valid (r c).1 i k) jk]
  exact z _ _ _ _ nx ny

theorem specified (u : Valid h i j) (s x y : Bool) :
    ∃ b, r b=row h s ∧ layer d b i=x ∧ layer d b j=y := by
  obtain ⟨a,ha,xa,la⟩ := anyLabel d (row h s) i u.hi x false
  obtain ⟨b,hb,xb,lb⟩ := anyLabel d (row h s) i u.hi x true
  have ne : a ≠ b := by rintro rfl; rw [la] at lb; contradiction
  have val : Valid (r a).1 i j := by rw [ha];exact u
  have diff := distinctLayer d val (ha.trans hb.symm) ne (xa.trans xb.symm)
  rcases bits _ _ y diff with e|e
  · exact ⟨a,ha,xa,e.symm⟩
  exact ⟨b,hb,xb,e.symm⟩

noncomputable def L (h : P) (s : Bool) (i j : P) (x y : Bool) : Bool :=
  if u : Valid h i j then lab d (Classical.choose (specified d u s x y)) i else false

theorem read (u : Valid h i j) {s x y : Bool}
    (e : r b = row h s) (hi : layer d b i = x) (hj : layer d b j = y) :
    L d h s i j x y = lab d b i := by
  rw [L,dite_eq_left u]
  have v : Valid (r b).1 i j := by rw [e];exact u
  obtain ⟨he,hx,hy⟩ := Classical.choose_spec (specified d u s x y)
  congr 1
  by_contra ne
  exact (distinctLayer d v (e.trans he.symm) (Ne.symm ne)
    (hi.trans hx.symm)) (hj.trans hy.symm)

noncomputable def extract : Pattern where
  L := L d
  flip := by
    intro h i j u s x y z ne eq
    obtain ⟨a,ha,xa,ya⟩ := specified d u s x y
    obtain ⟨b,hb,xb,zb⟩ := specified d u s x z
    rw [read d u ha xa ya,read d u hb xb zb] at eq
    have e := unique d (ha.trans hb.symm) (i:=i) (by rw [ha];exact u.hi) (xa.trans xb.symm) eq
    rw [e] at ya
    exact ne (ya.symm.trans zb)
  turn := by
    intro h i j k u v jk s x y
    obtain ⟨a,ha,xa,ya⟩ := specified d u s x y
    have eq := law d (show Valid (r a).1 i j by rw [ha];exact u)
      (show Valid (r a).1 i k by rw [ha];exact v) jk
    rw [xa,ya] at eq
    exact (read d u ha xa ya).trans (read d v ha xa eq.symm).symm
  pair := by
    intro h k i j u v s t x y ne eq ej
    obtain ⟨a,ha,xa,ya⟩ := specified d u s x y
    obtain ⟨b,hb,xb,yb⟩ := specified d v t x y
    rw [read d u ha xa ya,read d v hb xb yb] at eq
    rw [read d u.swap ha ya xa,read d v.swap hb yb xb] at ej
    have ai : (r a).1 ≠ i := by rw [ha];exact u.hi
    have aj : (r a).1 ≠ j := by rw [ha];exact u.hj
    have ei := equal d ai (by rw [hb];exact v.hi) (xa.trans xb.symm) eq
    have ej' := equal d aj (by rw [hb];exact v.hj) (ya.trans yb.symm) ej
    have ng : (point d a i).2.1 ≠ (point d a j).2.1 := by
      rw [group d ai,group d aj];exact u.ij
    have e := (d.pairs (point d a i) (point d a j) ng).unique
      (y₁:=a) (y₂:=b) ⟨occurs d a i,occurs d a j⟩
      ⟨ei.symm ▸ occurs d b i,ej'.symm ▸ occurs d b j⟩
    have f : row h s = row k t := ha.symm.trans ((congrArg r e).trans hb)
    rcases ne with n|n
    · exact n (congrArg Prod.fst f)
    · apply n
      simpa only [row,bitNum] using congrArg (fun z : C => bit z.2) f

end Obstruction

theorem noTwoFour : ¬ExistsFrame 2 4 := by
  rintro ⟨B,_,r,p,d⟩
  exact (Obstruction.extract d).impossible

end Frames
