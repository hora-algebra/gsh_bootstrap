module

public import GSH.Mixed.Vote

@[expose] public section

/-!
The finite test compilation of a chronological step is given
by separate queries about individual launches, their readings and
a single older or later challenge. The election itself requires
no additional oracle.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Agenda
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D K U V J : Type} {d : Nat} {p : Param} {T : Action α M V}
variable (G : Agenda T p D K U J d)
variable {q : Entry p.L K U} {t x y : Geom.Tape α M D d} {b i : Nat}
variable {e : Remedy (Entry p.L K U) V} {w : Bool}

theorem present :
    G.ballot.present q x y e ↔
      ∃ i v, G.focus q (x++y) x.length=some (i,v) ∧
        remedy (G.poll q.1 (x++y)) i v=e := by
  constructor
  · rintro ⟨w,l,t,rfl,a,no⟩
    change G.own _ _ _ _ _ at a
    have u := (G.refusal (q:=q) (x:=l) (t:=t) (y:=y) (w:=w) a.1)
    exact ⟨_,G.paid.mp ⟨a,fun b => no (u.mpr b)⟩⟩
  · rintro ⟨i,v,h,u⟩
    obtain ⟨a,no⟩ := G.paid.mpr ⟨v,h,u⟩
    have pos := (G.position h).2
    have rep : ∃ w l t, x=l++t ∧ key w l.length=i := by
      cases i with
      | zero => exact ⟨true,[],x,rfl,rfl⟩
      | succ i => exact ⟨false,x.take i,x.drop i,(List.take_append_drop _ _).symm,
          by simp [key,Nat.min_eq_left (show i≤x.length by omega)]⟩

    obtain ⟨w,l,t,rfl,rfl⟩ := rep
    exact ⟨w,l,t,rfl,a,fun b => no ((G.refusal (q:=q) (x:=l) (t:=t) (y:=y)
      (w:=w) a.1).mp b)⟩

theorem equivalent : G.ballot.round G.seat=G.round := by
  have eq : (G.ballot.round G.seat).step=G.round.step := by
    funext q x y
    dsimp only [Ballot.round,Ballot.choose,round]
    cases hit : G.focus q (x++y) x.length with
    | none =>
      have empty : ¬∃ e, G.ballot.present q x y e := by
        rintro ⟨e,h⟩
        obtain ⟨_,_,p,_⟩ := G.present.mp h
        rw [hit] at p
        contradiction
      rw [dite_eq_right empty]
      rfl
    | some pair =>
      obtain ⟨i,v⟩ := pair
      have available : ∃ e, G.ballot.present q x y e :=
        ⟨_,G.present.mpr ⟨i,v,hit,rfl⟩⟩
      obtain ⟨j,w,b,c⟩ := G.present.mp available.choose_spec
      rw [hit] at b
      cases b
      rw [dite_eq_left available,←c]
      rfl
  exact congrArg (Round.mk G.seat) eq

structure Finite : Prop where
  fields : ∀ q, Bilateral (G.query q)
  idle : ∀ q, Bilateral (G.idle q)
  offer : ∀ q w e, Tri (G.offered q w e)
  before : ∀ q w, Quad (G.checkLeft q w)
  inside : ∀ q w, Quad (G.checkRight q w)

theorem Finite.regular (r : G.Finite) : G.ballot.Regular :=
  ⟨r.fields,r.idle,r.offer,r.before,r.inside,
   fun _ _ => ⟨Capsule.still _,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩⟩

theorem finite_steps (r : G.Finite) (hu : Listed U) (hk : Listed K) (hv : Listed V)
    (q : Entry p.L K U) : Bilateral (G.round.step q) := by
  rw [←G.equivalent]
  exact (Finite.regular G r).steps (entry_listed _ hk hu) hv PacketSpec.bools G.seat q

end
end GSH.Mixed.Hot.Agenda

