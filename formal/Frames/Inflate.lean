import Frames.Square

/-! Inflation by a resolvable transversal design. -/
namespace Frames
open Fintype
variable {I G X : Type} [Fintype I] [Fintype G] [Fintype X]

def Plan.inflate (d : Plan I G) (s : Square X) : Plan I (X × G) where
  B := d.B × (X × X)
  r b := ((d.r b.1).1, s.col b.2 3,(d.r b.1).2)
  p b i := ((d.p b.1 i).1,(d.p b.1 i).2.1,s.col b.2 i.castSucc,(d.p b.1 i).2.2)
  num := by
    have h := congrArg (fun z => card X^2*z) d.num
    simp only [card_prod]
    ring_nf at h ⊢
    exact h
  mark b := d.mark b.1
  points := by
    rintro ⟨i,u,v⟩ ⟨m,j,x,y⟩ ne
    obtain ⟨b,t,hr,hp⟩ := d.points (i,v) (m,j,y) ne
    obtain ⟨w,⟨h1,h2⟩,_⟩ := s.pair 3 t.castSucc (Fin.castSucc_ne_last t).symm u x
    exact ⟨(b,w),t,by simp [hr,h1],by simp [hp,h2]⟩
  pairs := by
    rintro ⟨m,i,u,v⟩ ⟨l,j,x,y⟩ ne
    obtain ⟨b,t,a,hp,hq⟩ := d.pairs (m,i,v) (l,j,y) ne
    have diff : t ≠ a := by
      intro h
      rw [h] at hp
      exact ne (congrArg (fun z : Cell I G => z.2.1) (hp.symm.trans hq))
    obtain ⟨w,⟨h1,h2⟩,_⟩ := s.pair t.castSucc a.castSucc (by simpa using diff) u x
    exact ⟨(b,w),t,a,by simp [hp,h1],by simp [hq,h2]⟩

theorem Family.scale {g n : ℕ} (d : Family g n) (q : ℕ) [NeZero q] (ok : q=4 ∨ q%2=1) :
    Family (q*g) n := by
  obtain ⟨b⟩ := d
  exact (b.inflate (Square.standard q ok)).asFamily (by simp) (card_fin n)
end Frames
