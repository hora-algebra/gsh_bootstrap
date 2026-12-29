module

public import GSH.Mixed.Geom.Trial

@[expose] public section

/-! The existence induction follows only genuine placements
on the actual word. In particular the previous right may be
fixed once and for all before selecting the next contact. -/
set_option autoImplicit false
namespace GSH.Mixed.Trial
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α V I : Type} {g : RawScale} {R : Raw α g}
    {w u z t : Word α} {p q h v : Nat} {a : Region}
    {i : V ⊕ I} {l r : I}


variable {S K M N : Type} {D : Reading α S K V I} {E : Engine N K S M V} {T : Action α M V}
    {J : Book α V I}

structure Supply (J : Book α V I) (R : Raw α g) where
  admissible : Word α → Nat → V ⊕ I → Prop
  initial : ∀ x w, admissible w 0 (.inl x)
  choose : ∀ {w p q i a}, J.tests.Opportunity R w p q i a →
    J.points w p i → admissible w q i →
    ∃ l : I, (J.cut l).word=w ∧ J.permit i l ∧
      (J.cut l).place R a ∧ admissible w (a.need g w.length) (.inr l)

namespace Supply
variable (U : Supply J R)

def along (i : V ⊕ I) (w : Word α) : Prop :=
  ∃ whole p q, w=whole.drop p ∧ (R.layout whole).Route p q ∧
    J.tests.Origin R whole p q i ∧ J.points whole p i ∧ U.admissible whole q i

theorem progress (D : Reading α S K V I) (E : Engine N K S M V) (T : Action α M V) :
    (J.tests.system g R D E T).Progress U.along where
  initial := fun x w => ⟨w,0,0,List.drop_zero.symm,R.circuit w,.start x,rfl,U.initial x w⟩
  step := by
    rintro i w ⟨whole,p,q,rfl,route,entry,points,good⟩
    cases route with
    | done _ _ limit =>
      obtain ⟨positive,endView⟩ := entry.closes
      exact Or.inl ⟨_,positive,by rw [List.length_drop]; omega,endView,rfl⟩
    | @step _ _ a offer access space next =>
      obtain ⟨l,rfl,permit,put,again⟩ :=
        U.choose (a:=a) ⟨entry,offer,access,space⟩ points good
      have place := put.1
      obtain ⟨pos,room,bound,later,order⟩ := space _ _ place.fits
      let x := J.cut l
      have length : 0<(part x.word p x.a).length := by
        rw [Geom.part_length _ (Nat.le_trans x.order (Nat.le_of_lt x.before))]
        exact Nat.sub_pos_of_lt pos
      have incoming := entry.intermediate pos room (by omega)
      have newStart : J.tests.Origin R x.word x.b (a.need g x.word.length) (.inr l) :=
        .arrive offer place put.2.1 later (Book.seen put)
      have sent : J.tests.left i l (part x.word p x.a) := by
        change J.use i l ∧ _=_
        unfold Book.use
        rw [Book.starts points]
        exact ⟨⟨permit,points,pos⟩,rfl⟩
      refine Or.inr ⟨part x.word p x.a,part x.word x.a x.b,x.word.drop x.b,l,
        ⟨length,?_,incoming,l,sent⟩,place.pads,?_,length,
        x.word,x.b,a.need g x.word.length,rfl,next _ _ place.fits,newStart,⟨rfl,rfl⟩,again⟩
      · rw [Geom.part_length _ (Nat.le_trans x.order (Nat.le_of_lt x.before))]
        exact Nat.sub_le_iff_le_add'.mpr bound
      exact (Tests.split_drop x.word (Nat.le_of_lt pos)).trans
        (congrArg (List.append (part x.word p x.a)) (Tests.split_drop x.word order))

include U in
theorem graph (slope : D.Slope E T) (valid : E.Valid T)
    (agree : J.tests.Joint R D E T) :
    ∃ F : System α V I, ∃ γ : Word α → V, F.Bounded g.limit ∧
      ∀ x y w, F.graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) := by
  refine ⟨_,Tests.value D E T (.inl T.zero),J.tests.bounded g R D E T,?_⟩
  intro x y w
  rw [(J.tests.system g R D E T).graph_iff agree.sound (U.progress D E T)]
  change Tests.value D E T (.inl x) w=y ↔ _
  rw [slope.affine valid,eq_comm]

end Supply
end
end GSH.Mixed.Trial
