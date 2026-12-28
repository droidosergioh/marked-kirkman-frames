import Frames.Exact

/-! Counting restrictions on marked frames. -/
namespace Frames
open Fintype Function

/-- Pair the other points on each block through a fixed point. -/
theorem paired {U B : Type} [Fintype U] [Fintype B] (t : B → Tri U) (x : U) (S : U → Prop)
    (out : ¬S x) (inj : ∀ b, Injective (t b))
    (pairs : ∀ y, S y → ∃! b, Has (t b) x ∧ Has (t b) y)
    (close : ∀ b i j k, t b i = x → S (t b j) → k ≠ i → S (t b k)) :
    Nat.card {y // S y} % 2 = 0 := by
  classical
  let T := {b : B // Has (t b) x ∧ ∃ j, S (t b j)}
  have there (a : T) : ∃ i, t a.val i = x := a.property.1
  choose i hi using there
  let f (z : T × Fin 2) := t z.1.val ((i z.1).succAbove z.2)
  have ok (z) : S (f z) := by
    obtain ⟨j,hj⟩ := z.1.property.2
    exact close _ _ j _ (hi z.1) hj (Fin.succAbove_ne _ _)
  let g (z) : {y // S y} := ⟨f z,ok z⟩
  have bi : Bijective g := by
    constructor
    · rintro ⟨a,p⟩ ⟨b,q⟩ he
      have eq : f (a,p) = f (b,q) := congrArg Subtype.val he
      have ab : a = b := by
        apply Subtype.ext
        exact (pairs _ (ok (a,p))).unique ⟨a.property.1,⟨_,rfl⟩⟩ ⟨b.property.1,⟨_,eq.symm⟩⟩
      subst b
      exact Prod.ext rfl (Fin.succAbove_right_injective (inj a.val eq))
    · rintro ⟨y,hy⟩
      obtain ⟨b,⟨h,⟨j,hj⟩⟩,_⟩ := pairs y hy
      let a : T := ⟨b,h,j,hj.symm ▸ hy⟩
      have ne : j ≠ i a := by
        intro e
        have eq : x = y := (hi a).symm.trans ((congrArg (t b) e.symm).trans hj)
        exact out (eq.symm ▸ hy)
      obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq ne
      exact ⟨(a,p),Subtype.ext (by change t b _ = y; rw [hp,hj])⟩
  rw [Nat.card_eq_fintype_card,← card_congr (Equiv.ofBijective g bi),card_prod,card_fin]
  omega

theorem necessary (g n : ℕ) [NeZero g] (lo : 2 ≤ n) (h : ExistsFrame g n) :
    4 ≤ n ∧ g*(n-1)%2 = 0 := by
  classical
  obtain ⟨B,_,r,p,d⟩ := h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let X := Cell (Fin n) (Fin g)
  let x : X := (false,a,0)
  obtain ⟨⟨w,i⟩,_,_⟩ := d.partition (b,0) x (by simp [x,a,b,Fin.ext_iff])
  have lower : 4 ≤ n := by
    let g : Option (Fin 3) → Fin n := fun i =>
      match i with | none => (r w).1 | some j => (p w j).2.1
    have inj : Injective g := by
      rintro (_|j) (_|k) he
      · rfl
      · exact (d.misses w k he).elim
      · exact (d.misses w j he.symm).elim
      · by_cases eq : j = k
        · rw [eq]
        exact (d.transversal w j k eq he).elim
    simpa using card_le_of_injective g inj
  let S := fun y : X => y.1 = false ∧ y.2.1 ≠ a
  have inj (w) : Injective (p w) := by
    intro i j he
    by_contra hn
    exact d.transversal _ _ _ hn (congrArg (fun y : X => y.2.1) he)
  have par := paired p x S (by simp [S,x]) inj
    (fun y hy => d.pairs x y hy.2.symm)
    (by
      intro w i j k hi hj ne
      have hxy : x ≠ p w j :=
        fun e => hj.2 (congrArg (fun y : X => y.2.1) e.symm)
      refine ⟨d.closed w _ _ hxy rfl hj.1 ⟨i,hi⟩ ⟨j,rfl⟩ k,?_⟩
      have hh := d.transversal w k i ne
      rw [hi] at hh
      exact hh)
  let e : {y : X // S y} ≃ {j : Fin n // j ≠ a} × Fin g := {
    toFun := fun y => (⟨y.val.2.1,y.property.2⟩,y.val.2.2)
    invFun := fun y => ⟨(false,y.1.val,y.2),rfl,y.1.property⟩
    left_inv := fun y => Subtype.ext (Prod.ext y.property.1.symm rfl)
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,card_prod,card_subtype_compl (fun j => j = a),
    card_subtype_eq,card_fin,card_fin] at par
  exact ⟨lower,by rw [mul_comm]; exact par⟩

end Frames
