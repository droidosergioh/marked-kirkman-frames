import Frames.Palette

/-! A byte representation for the two small colored tables. The auxiliary
value zero in coloredEdge can credit only a diagonal pair. -/
namespace Frames.Paint
open Fintype Table Cyclic

def coloredEdge (t h z u v k : ℕ) :=
  seen (fun i => if word h t i=z then word u 16 i*16+word v 16 i else 0) k

def good (t k h : ℕ) (d : Table.Data) : Prop :=
  every (localMark 16 d) k = true ∧
  full 4 (t*2) 4 (edge 16 d.r d.a k ||| edge 16 d.r d.b k ||| edge 16 d.r d.c k) ∧
  ∀ z : Fin t, let e := coloredEdge t h z.val
    full 4 4 4 (e d.a d.b k ||| e d.b d.a k ||| e d.a d.c k ||| e d.c d.a k |||
      e d.b d.c k ||| e d.c d.b k)

instance (t k h : ℕ) (d : Table.Data) : Decidable (good t k h d) := by
  unfold good
  dsimp only
  infer_instance

variable {t k h u v : ℕ} [NeZero t]

def hue (t : ℕ) [NeZero t] (h i : ℕ) : Fin t :=
  ⟨word h t i,Nat.mod_lt _ (NeZero.pos _)⟩

theorem hitClass (x : Slot (Fin 4) (Fin (t*2))) (y : V4)
    (e : (edge 16 u v k).testBit (roundNo x*16+pointNo y) = true) :
    ∃ i : Fin k, unpackR 4 (t*2) ((u >>> (8*i.val))%256) = x ∧ vertex 4 2 v i.val = y := by
  obtain ⟨i,hi,hj⟩ := edgeHit (N:=16) (pointBound y) e
  exact ⟨i,by rw [hi,unpackRound],by rw [vertex,hj,unpackPoint]⟩

theorem hitColor (z : Fin t) (x y : V4) (ne : x.2.1 ≠ y.2.1)
    (e : (coloredEdge t h z.val u v k).testBit (pointNo x*16+pointNo y) = true) :
    ∃ i : Fin k, hue t h i.val=z ∧ vertex 4 2 u i.val=x ∧ vertex 4 2 v i.val=y := by
  obtain ⟨i,hi⟩ := seenHit _ _ _ e
  have wu : word v 16 i.val < 16 := Nat.mod_lt _ (by decide)
  by_cases eq : word h t i.val = z.val
  · rw [ite_eq_left eq] at hi
    obtain ⟨a,b⟩ := Table.split wu (pointBound y) hi
    exact ⟨i,Fin.ext eq,by rw [vertex,a,unpackPoint],by rw [vertex,b,unpackPoint]⟩
  rw [ite_eq_right eq] at hi
  have hx := pointGroup x
  have hy := pointGroup y
  exfalso
  exact ne (Fin.ext (by omega))

noncomputable def toPalette {d : Table.Data} (ok : good t k h d) (size : k=32*t) :
    Palette (Fin t) :=
  let f : Fin (t*2) ≃ Fin t × Fin 2 := equivOfCardEq (by simp)
  { B := Fin k
    r := fun i =>
      let c := unpackR 4 (t*2) ((d.r >>> (8*i.val))%256)
      (c.1,f c.2)
    p := fun i => tri (vertex 4 2 d.a i) (vertex 4 2 d.b i) (vertex 4 2 d.c i)
    color := fun i => hue t h i.val
    num := by simpa only [card_fin] using size
    mark := by
      intro i
      apply marked
      rw [bit_eq,bit_eq,bit_eq]
      exact of_decide_eq_true (everyGet ok.1 i)
    points := by
      intro c y ne
      let x : Slot (Fin 4) (Fin (t*2)) := (c.1,f.symm c.2)
      have hh := off (NeZero.pos (t*2)) (show 0<2*2 by decide) ok.2.1
        (roundBound x) (pointBound y)
        (by rw [roundGroup,pointGroup]; exact fun he => ne (Fin.ext he))
      simp only [Nat.testBit_or,Bool.or_eq_true] at hh
      rcases hh with (a|b)|u
      · obtain ⟨i,h1,h2⟩ := hitClass x y a
        exact ⟨i,0,by simp [h1,x],h2⟩
      · obtain ⟨i,h1,h2⟩ := hitClass x y b
        exact ⟨i,1,by simp [h1,x],h2⟩
      · obtain ⟨i,h1,h2⟩ := hitClass x y u
        exact ⟨i,2,by simp [h1,x],h2⟩
    pairs := by
      intro z x y ne
      have hh := off (show 0<2*2 by decide) (show 0<2*2 by decide) (ok.2.2 z)
        (pointBound x) (pointBound y)
        (by rw [pointGroup,pointGroup]; exact fun he => ne (Fin.ext he))
      simp only [Nat.testBit_or,Bool.or_eq_true] at hh
      rcases hh with ((((a|b)|c)|l)|m)|w
      · obtain ⟨i,h1,h2,h3⟩ := hitColor z x y ne a
        exact ⟨i,0,1,h1,h2,h3⟩
      · obtain ⟨i,h1,h2,h3⟩ := hitColor z x y ne b
        exact ⟨i,1,0,h1,h2,h3⟩
      · obtain ⟨i,h1,h2,h3⟩ := hitColor z x y ne c
        exact ⟨i,0,2,h1,h2,h3⟩
      · obtain ⟨i,h1,h2,h3⟩ := hitColor z x y ne l
        exact ⟨i,2,0,h1,h2,h3⟩
      · obtain ⟨i,h1,h2,h3⟩ := hitColor z x y ne m
        exact ⟨i,1,2,h1,h2,h3⟩
      · obtain ⟨i,h1,h2,h3⟩ := hitColor z x y ne w
        exact ⟨i,2,1,h1,h2,h3⟩ }

end Frames.Paint
