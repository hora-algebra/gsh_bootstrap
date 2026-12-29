module

public import GSH.Mixed.Agenda

@[expose] public section

/-!
Replace a page election by the absence of any earlier signed,
weak or later prediction conflict. Position zero of the tape
may have a fresh opening as well as the installation. Rejection
is tested through the current ordered prefix, including every
older outstanding opportunity.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Agenda
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D K U V J : Type} {d : Nat} {p : Param} {T : Action α M V}
variable (G : Agenda T p D K U J d)

def key (w : Bool) (b : Nat) := if w then 0 else b+1

def own (q : Entry p.L K U) (t : Geom.Tape α M D d) (i b : Nat)
    (e : Remedy (Entry p.L K U) V) :=
  let B := G.poll q.1 t
  B.atPoint G.times G.table i b ∧
    (B.kind i=.slot → (B.request i).terminal=false → (B.notice i).weak) ∧
    ∃ v, (B.request i).order.run p.L (G.fresh q)=some v ∧ remedy B i v=e

def offered (q : Entry p.L K U) (w : Bool) (e : Remedy (Entry p.L K U) V)
    (x t y : Geom.Tape α M D d) :=
  G.own q (x++t++y) (key w x.length) (x++t).length e

def refuse (q : Entry p.L K U) (w : Bool) (t : Geom.Tape α M D d) (l i : Nat) :=
  (G.poll q.1 t).Reject G.times G.table (key w l) i

def checkLeft (q : Entry p.L K U) (w : Bool) (a b t y : Geom.Tape α M D d) :=
  G.refuse q w (a++b++t++y) (a++b).length 0 ∨
    G.refuse q w (a++b++t++y) (a++b).length (a.length+1)

def checkRight (q : Entry p.L K U) (w : Bool) (x a b y : Geom.Tape α M D d) :=
  G.refuse q w (x++(a++b)++y) x.length ((x++a).length+1)

def ballot : Ballot (Geom.Symbol α M D d) (Entry p.L K U) J V Bool :=
  ⟨G.query,G.idle,G.offered,G.checkLeft,G.checkRight,fun _ _ _ _ _ _ => False⟩

variable {q : Entry p.L K U} {t x y : Geom.Tape α M D d} {b i : Nat}
variable {e : Remedy (Entry p.L K U) V} {w : Bool}

theorem refusal (h : (G.poll q.1 (x++t++y)).atPoint G.times G.table
    (key w x.length) (x++t).length) :
    G.ballot.rejected q w x t y ↔ ∃ j, G.refuse q w (x++t++y) x.length j := by
  constructor
  · rintro (⟨a,b,rfl,r⟩|⟨a,b,rfl,r⟩|⟨_,_,_,r⟩)
    · exact r.elim (fun u => ⟨_,u⟩) (fun u => ⟨_,u⟩)
    · exact ⟨_,r⟩
    · exact False.elim r
  · rintro ⟨j,r⟩
    have k := (G.poll q.1 (x++t++y)).earlier _ _ h.1.2.2 r
    rw [h.2,List.length_append] at k
    cases j with
    | zero =>
      refine .inl ⟨[],x,rfl,?_⟩
      exact Or.inl r
    | succ j =>
      by_cases prior : j≤x.length
      · let a := x.take j
        let b := x.drop j
        have cut : x=a++b := (List.take_append_drop j x).symm
        refine .inl ⟨a,b,cut,?_⟩

        have l : a.length=j := by simp only [a,List.length_take,Nat.min_eq_left prior]
        change G.checkLeft _ _ _ _ _ _
        unfold checkLeft
        rw [←cut,l]
        exact Or.inr r
      · let a := t.take (j-x.length)
        let b := t.drop (j-x.length)
        have cut : t=a++b := (List.take_append_drop _ _).symm
        have l : (x++a).length=j := by
          simp only [a,List.length_append,List.length_take]
          omega
        refine .inr (.inl ⟨a,b,cut,?_⟩)
        change G.checkRight _ _ _ _ _ _
        unfold checkRight
        rw [←cut,l]
        exact r

theorem paid :
    G.own q t i b e ∧ (¬∃ j, (G.poll q.1 t).Reject G.times G.table i j) ↔
    ∃ v, G.focus q t b=some (i,v) ∧ remedy (G.poll q.1 t) i v=e := by
  constructor
  · rintro ⟨⟨z,w,v,k,r⟩,no⟩
    exact ⟨v,G.payment.mpr ⟨z,((G.poll _ _).one_check G.times G.table z.1.1 z.1.2.2).mpr
      ⟨w,fun ⟨j,_,a⟩ => no ⟨j,a⟩⟩,k⟩,r⟩
  · rintro ⟨v,h,r⟩
    obtain ⟨z,k,c⟩ := G.payment.mp h
    obtain ⟨w,no⟩ := ((G.poll _ _).one_check G.times G.table z.1.1 z.1.2.2).mp k
    exact ⟨⟨z,w,v,c,r⟩,fun ⟨j,a⟩ => no ⟨j,(G.poll _ _).earlier _ _ z.1.2.2 a,a⟩⟩

end
end GSH.Mixed.Hot.Agenda

