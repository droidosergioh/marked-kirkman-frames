import Frames.Plan

/-! Exactness from coverage and counting. All blocks are indexed, so even
two identical blocks with different indices would violate uniqueness. -/

namespace Frames
open Fintype Function

theorem exactCover {I L D : Type} [Fintype I] [Fintype L] [Fintype D]
    (f : D → (I × I) × L)
    (size : card D + card L * card I = card L * card I ^ 2)
    (hit : ∀ i j : I, i ≠ j → ∀ u, ∃ d, f d = ((i,j),u)) :
    Injective f ∧ ∀ d, (f d).1.1 ≠ (f d).1.2 := by
  classical
  let W := {p : I × I // p.1 ≠ p.2} × L
  let v (w : W) := (w.1.val,w.2)
  have covers (w : W) : ∃ d, f d = v w := hit _ _ w.1.property _
  choose g hg using covers
  have iv : Injective v := by
    rintro ⟨x,u⟩ ⟨y,z⟩ h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext ha) hb
  have ig : Injective g := fun x y h => iv ((hg x).symm.trans ((congrArg f h).trans (hg y)))
  have eq : card W = card D := by
    simp only [W,card_prod,offCard]
    rw [mul_comm _ (card L),Nat.mul_sub,← pow_two,← size,Nat.add_sub_cancel]
  have sg := ((bijective_iff_injective_and_card _).mpr ⟨ig,eq⟩).surjective
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := sg x
    obtain ⟨b,rfl⟩ := sg y
    rw [hg,hg] at he
    exact congrArg g (iv he)
  · intro d
    obtain ⟨a,rfl⟩ := sg d
    rw [hg]
    exact a.1.property

/-- A frame on n groups of size 2g, resolved into g partial classes per
group. Points are pairs (layer,(group,label)); layer false is the subdesign.
Blocks are indexed by B. The first two properties express exact partitions
outside the hole and the third forbids intragroup pairs. -/
structure IsFrame {I G B : Type} (r : B → Slot I G) (p : B → Tri (Cell I G)) : Prop where
  misses : ∀ b i, (r b).1 ≠ (p b i).2.1
  partition : ∀ c x, c.1 ≠ x.2.1 → ∃! z : B × Fin 3, r z.1 = c ∧ p z.1 z.2 = x
  transversal : ∀ b i j, i ≠ j → (p b i).2.1 ≠ (p b j).2.1
  pairs : ∀ x y, x.2.1 ≠ y.2.1 → ∃! b, Has (p b) x ∧ Has (p b) y
  closed : ∀ b, Inside (fun x => x.1 = false) (p b)

def ExistsFrame (g n : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (r : B → Slot (Fin n) (Fin g))
    (p : B → Tri (Cell (Fin n) (Fin g))), IsFrame r p

namespace Plan
variable {I G : Type} [Fintype I] [Fintype G] (d : Plan I G)

theorem exactness : IsFrame d.r d.p := by
  classical
  let f (z : d.B × Fin 3) : (I × I) × G × Bool × G :=
    let x := d.p z.1 z.2
    (((d.r z.1).1,x.2.1),(d.r z.1).2,x.1,x.2.2)
  have fsz : card (d.B × Fin 3) + card (G × Bool × G) * card I =
      card (G × Bool × G) * card I ^ 2 := by
    simp only [card_prod,card_fin,card_bool]
    rw [show card G * (2*card G) = 2*card G^2 by ring]
    exact d.num
  have fc (i j : I) (ne : i ≠ j) (u : G × Bool × G) : ∃ z, f z = ((i,j),u) := by
    rcases u with ⟨s,a,t⟩
    obtain ⟨b,k,hr,hp⟩ := d.points (i,s) (a,j,t) ne
    exact ⟨(b,k), by simp [f,hr,hp]⟩
  obtain ⟨fi,fo⟩ := exactCover f fsz fc
  let D := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
  let l (z : d.B × D) : (I × I) × (Bool × G) × (Bool × G) :=
    let x := d.p z.1 z.2.val.1
    let y := d.p z.1 z.2.val.2
    ((x.2.1,y.2.1),(x.1,x.2.2),(y.1,y.2.2))
  have lsz : card (d.B × D) + card ((Bool × G) × (Bool × G)) * card I =
      card ((Bool × G) × (Bool × G)) * card I ^ 2 := by
    simp only [D,card_prod,offCard,card_fin,card_bool]
    have h := congrArg (2*·) d.num
    norm_num
    ring_nf at h ⊢
    exact h
  have lc (i j : I) (ne : i ≠ j) (u : (Bool × G) × (Bool × G)) :
      ∃ z, l z = ((i,j),u) := by
    rcases u with ⟨⟨a,s⟩,b,t⟩
    obtain ⟨w,p,q,hp,hq⟩ := d.pairs (a,i,s) (b,j,t) ne
    have pq : p ≠ q := by
      intro e
      subst q
      exact ne (congrArg (fun x => x.2.1) (hp.symm.trans hq))
    exact ⟨(w,⟨(p,q),pq⟩),by simp [l,hp,hq]⟩
  obtain ⟨li,lo⟩ := exactCover l lsz lc
  refine ⟨fun b i => fo (b,i),?_,fun b i j ne => lo (b,⟨(i,j),ne⟩),?_,
    fun b => (d.mark b).inside⟩
  · intro c x ne
    obtain ⟨b,i,hr,hp⟩ := d.points c x ne
    refine ⟨(b,i),⟨hr,hp⟩,?_⟩
    rintro ⟨w,j⟩ ⟨hw,hj⟩
    apply fi
    change d.r w = c at hw
    change d.p w j = x at hj
    simp [f,hw,hj,hr,hp]
  · intro x y ne
    obtain ⟨b,i,j,hi,hj⟩ := d.pairs x y ne
    have ij : i ≠ j := by
      intro e
      subst j
      exact ne (congrArg (fun p => p.2.1) (hi.symm.trans hj))
    refine ⟨b,⟨⟨i,hi⟩,⟨j,hj⟩⟩,?_⟩
    rintro w ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    have st : s ≠ t := by
      intro e
      subst t
      exact ne (congrArg (fun p => p.2.1) (hs.symm.trans ht))
    have he : l (w,⟨(s,t),st⟩) = l (b,⟨(i,j),ij⟩) := by simp [l,hs,ht,hi,hj]
    exact congrArg Prod.fst (li he)

include d in
theorem existsFrame {n g : ℕ} (hi : card I = n) (hg : card G = g) : ExistsFrame g n := by
  let e := d.reindex (equivOfCardEq (hi.trans (card_fin n).symm))
    (equivOfCardEq (hg.trans (card_fin g).symm))
  exact ⟨e.B,inferInstance,e.r,e.p,e.exactness⟩

end Plan
end Frames
