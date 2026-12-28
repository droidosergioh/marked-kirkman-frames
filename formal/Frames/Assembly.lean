import Frames.Patch

/-! Give each master point card K new groups, with card L marks per
group. Each old group is filled using the same single additional group.
Two useful choices of (card K, card L) are (2,3) and (6,1). -/

namespace Frames
open Fintype
abbrev Plus (K X : Type) := (X × K) ⊕ Unit

theorem sizePlus (K X : Type) [Fintype K] [Fintype X] :
    card (Plus K X) = card K*card X+1 := by
  simp [Plus,mul_comm]

namespace Master
variable {K L : Type}
variable {Z T : Type} {A : Z → Type} (d : Master A T)
variable [Fintype Z] [Fintype T] [∀ z, Fintype (A z)]

def onBlock (t : T) : Slot (d.W t) (K × L) → Slot (Plus K (Sigma A)) L :=
  fun x => (.inl (d.place t x.1,x.2.1),x.2.2)

def onGroup (z : Z) : Slot (Plus K (A z)) L → Slot (Plus K (Sigma A)) L
  | (.inl (u,b),j) => (.inl (⟨z,u⟩,b),j)
  | (.inr _,j) => (.inr (),j)

variable [Fintype K] [Fintype L]
variable (rows : ∀ t, Plan (d.W t) (K × L)) (fills : ∀ z, Plan (Plus K (A z)) L)

def allRows : Patch (Plus K (Sigma A)) L :=
  Patch.join fun t => Patch.push (rows t) (d.onBlock t)

def allGroups : Patch (Plus K (Sigma A)) L :=
  Patch.join fun z => Patch.push (fills z) (onGroup (A := A) z)

def combined : Patch (Plus K (Sigma A)) L :=
  Patch.append (d.allRows rows) (allGroups fills)

theorem covered (x y : Slot (Plus K (Sigma A)) L) (ne : x.1 ≠ y.1) :
    (d.combined rows fills).covers x y := by
  rcases x with ⟨⟨⟨⟨z,u⟩,a⟩⟩|⟨_⟩,i⟩ <;> rcases y with ⟨⟨⟨⟨w,v⟩,b⟩⟩|⟨_⟩,j⟩
  · by_cases eq : z = w
    · subst w
      apply Patch.right
      apply Patch.joinCovers z
      refine Patch.onImage (fills z) (onGroup (A:=A) z) (.inl (u,a),i) (.inl (v,b),j) ?_
      intro h
      exact ne (congrArg (fun s => (onGroup (A:=A) z (s,i)).1) h)
    obtain ⟨t,⟨⟨h,hh⟩,⟨k,hk⟩⟩,_⟩ := d.blocks ⟨z,u⟩ ⟨w,v⟩ eq
    have nk : h ≠ k := by
      intro e
      subst k
      exact eq (congrArg Sigma.fst (hh.symm.trans hk))
    apply Patch.left
    apply Patch.joinCovers t
    have done := Patch.onImage (rows t) (d.onBlock t) (h,a,i) (k,b,j) nk
    simpa only [onBlock,hh,hk] using done
  · apply Patch.right
    apply Patch.joinCovers z
    exact Patch.onImage (fills z) (onGroup (A:=A) z) (.inl (u,a),i) (.inr (),j) (by simp)
  · apply Patch.right
    apply Patch.joinCovers w
    exact Patch.onImage (fills w) (onGroup (A:=A) w) (.inr (),i) (.inl (v,b),j) (by simp)
  · exact (ne rfl).elim

omit [Fintype Z] [∀ z, Fintype (A z)] in
theorem rowCount :
    card (d.allRows rows).B * 3 + 2*(card K*card L)^2 * (∑ t, card (d.W t)) =
      2*(card K*card L)^2 * (∑ t, card (d.W t)^2) := by
  change card (Σ t, (rows t).B)*3 + _ = _
  rw [card_sigma,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have h := (rows t).num
  rw [card_prod] at h
  exact h

theorem fillCount :
    card (allGroups fills).B * 3 =
      2*(card K*card L)^2 * (∑ z, card (A z)^2) + 2*card K*card L^2 * card (Sigma A) := by
  change card (Σ z, (fills z).B)*3 = _
  rw [card_sigma,card_sigma,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have h := (fills z).num
  rw [sizePlus] at h
  apply Nat.add_right_cancel (m := 2*card L^2*(card K*card (A z)+1))
  rw [h]; ring

theorem combinedCount :
    card (d.combined rows fills).B * 3 + 2 * card L ^ 2 * card (Plus K (Sigma A)) =
      2 * card L ^ 2 * card (Plus K (Sigma A)) ^ 2 := by
  change card ((d.allRows rows).B ⊕ (allGroups fills).B)*3 + _ = _
  rw [card_sum,add_mul,fillCount,sizePlus]
  have h := congrArg (2*(card K*card L)^2 * ·) d.cardIdentity
  simp only [mul_add] at h
  have hr := d.rowCount rows
  ring_nf at h hr ⊢
  omega

def assemble : Plan (Plus K (Sigma A)) L :=
  (d.combined rows fills).toPlan (d.combinedCount rows fills) (d.covered rows fills)

theorem inductionStep (D E : Type) [Fintype D] [Fintype E] (width : card D*card E=6)
    (h : ∀ t, F6 (card (d.W t)))
    (f : ∀ z, Nonempty (Plan (Fin (card D*card (A z)+1)) E)) :
    Nonempty (Plan (Fin (card D*card (Sigma A)+1)) E) := by
  classical
  let e : D6 ≃ (D × E) := equivOfCardEq (by simp [D6,J,ZMod.card,width])
  let R (t : T) := ((Classical.choice (h t)).toGroups (d.W t) rfl).reindex (Equiv.refl _) e
  let G (z : Z) := (Classical.choice (f z)).toGroups (Plus D (A z)) (sizePlus _ _).symm
  exact ⟨(d.assemble R G).reindex (equivOfCardEq (by rw [sizePlus,card_fin])) (Equiv.refl E)⟩

end Master
end Frames
