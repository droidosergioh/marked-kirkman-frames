import Frames.Inflate
import Frames.Assembly

/-! Uniform versions of filling and expansion. -/
namespace Frames
open Fintype
namespace Master
variable {Z T : Type} {A : Z → Type} (d : Master A T)
variable [Fintype Z] [Fintype T] [∀ z, Fintype (A z)]

theorem width {m g : ℕ} (h : ∀ t, Family (m*g) (card (d.W t)))
    (f : ∀ z, Family g (m*card (A z)+1)) : Family g (m*card (Sigma A)+1) := by
  classical
  let e : Fin (m*g) ≃ (Fin m × Fin g) := equivOfCardEq (by simp)
  let R (t : T) := ((Classical.choice (h t)).toGroups (d.W t) rfl).reindex (Equiv.refl _) e
  let G (z : Z) := (Classical.choice (f z)).toGroups (Plus (Fin m) (A z))
    (by rw [sizePlus,card_fin])
  exact (d.assemble R G).asFamily (card_fin g) (by rw [sizePlus,card_fin])

def oneRow (n : ℕ) : Master (fun _ : Fin n => Unit) Unit where
  W _ := Fin n
  place _ i := ⟨i,()⟩
  diff _ _ _ h := h
  blocks := by
    rintro ⟨i,_⟩ ⟨j,_⟩ _
    exact ⟨(),⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,fun _ _ => rfl⟩

end Master

theorem Family.triple {g n : ℕ} (d : Family g n) (four : Family g 4) :
    Family g (3*n+1) := by
  have x := d.scale 3 (by decide)
  have h := (Master.oneRow n).width (g:=g) (m:=3)
    (fun _ => by change Family (3*g) (card (Fin n)); rwa [card_fin])
    (fun _ => by simpa using four)
  simpa [card_sigma] using h

end Frames
