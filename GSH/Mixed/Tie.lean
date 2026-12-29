module

public import GSH.Mixed.Archive

@[expose] public section

/-!
Proof of the causal simulation by the first possible arrival
on two competing continuations. When the words themselves
are equal there is no comparison to be made, in particular
at the terminal operation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Archive
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J Q : Type} {d : Nat}
variable {F : Rules α M D P U I K V d}
variable {B : Desk F Q J} {T : Action α M V}
variable {legal : Geom.Tape α M D d → Prop}
variable {G : Archive B T legal}
variable {A : Round (Geom.Symbol α M D d) Q J V}

def Agreement (G : Archive B T legal) (x y z : Geom.Tape α M D d) (i j : Q)
    (l r : Stroke Q J V) :=
  l.charge=r.charge ∧
    ((l.fresh=none ∧ r.fresh=none ∧ G.related x y z i j) ∨
    ∃ m n, l.fresh=some m ∧ r.fresh=some n ∧ G.related [] y z m n)

theorem Agreement.same (G : Archive B T legal) (x y : Geom.Tape α M D d)
    (i : Q) (l : Stroke Q J V) :
    G.Agreement x y y i i l l := by
  cases e : l.fresh with
  | none => exact ⟨rfl,.inl ⟨e,e,.inl ⟨rfl,rfl⟩⟩⟩
  | some m => exact ⟨rfl,.inr ⟨m,m,e,e,.inl ⟨rfl,rfl⟩⟩⟩

variable {s t : State α M D P U d} {a b : GSH.Pay.Tape K}
variable {p x y z : Geom.Tape α M D d} {i j : Q}

/-- Strict prefix data as of the preceding symbol. -/
structure Both (G : Archive B T legal) (s t : State α M D P U d) (a b : GSH.Pay.Tape K)
    (p x y z : Geom.Tape α M D d) (i j : Q) : Prop where
  left : G.rep ⟨s,a⟩ p i
  right : G.rep ⟨t,b⟩ p j

  first : s.front.bare=x++y
  second : t.front.bare=x++z
  diff : y≠z
  positive : x≠[]
  u : B.Clear ⟨s,a⟩ (x.length-1)
  v : B.Clear ⟨t,b⟩ (x.length-1)

namespace Both
variable (pair : G.Both s t a b p x y z i j)
include pair

theorem none (share : G.Shared) (test : G.Proof A)
    (miss : B.focus ⟨s,a⟩ x.length=none) :
    G.Agreement x y z i j (A.step i x y) (A.step j x z) := by
  have other := (share pair.right pair.left pair.second pair.first (Ne.symm pair.diff)
    pair.positive pair.v pair.u).silent miss
  have hx : x.length-1+1=x.length := by
    have z : x.length≠0 := fun e => pair.positive (List.eq_nil_of_length_eq_zero e)
    omega
  obtain ⟨ln,lc⟩ := Desk.silent T pair.first pair.second pair.diff (G.bare pair.left) miss
  obtain ⟨rn,rc⟩ := Desk.silent T pair.second pair.first (Ne.symm pair.diff) (G.bare pair.right) other
  rw [test pair.left x y pair.first pair.positive,test pair.right x z pair.second pair.positive]
  have one := pair.u.more (by rw [hx];exact miss)
  have two := pair.v.more (by rw [hx];exact other)
  rw [hx] at one two
  exact ⟨lc.trans rc.symm,.inl ⟨ln,rn,.inr ⟨_,_,_,pair.diff,pair.left,pair.right,
    pair.first,pair.second,one,two⟩⟩⟩

theorem some (share : G.Shared) (test : G.Proof A) {l : I} {r : GSH.Pay.Answer K U}
    (hit : B.focus ⟨s,a⟩ x.length=Option.some (l,r)) :
    G.Agreement x y z i j (A.step i x y) (A.step j x z) := by
  obtain ⟨k,other,amount⟩ := (share pair.left pair.right pair.first pair.second pair.diff
    pair.positive pair.u pair.v).hit hit
  have hx : x.length-1+1=x.length := by
    have zz : x.length≠0 := fun e => pair.positive (List.eq_nil_of_length_eq_zero e)
    omega
  have ordinary := Desk.shared_open pair.first pair.second pair.diff hit
  have regular := Desk.shared_open pair.second pair.first (Ne.symm pair.diff) other
  have win : F.localChoice s a=Option.some (l,r) :=
    pair.u.winner (by rw [hx];exact hit)
  have good : F.localChoice t b=Option.some (k,r) :=
    pair.v.winner (by rw [hx];exact other)
  obtain ⟨u,e⟩ := newStart pair.left win ordinary (Desk.index hit) pair.first
  obtain ⟨v,f⟩ := newStart pair.right good regular (Desk.index other) pair.second
  rw [test pair.left x y pair.first pair.positive,test pair.right x z pair.second pair.positive,
    Desk.site,Desk.site,hit,other]
  simp only [Desk.event,ordinary,regular,ite_false]
  exact ⟨amount,.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,_,pair.diff,u,v,e,f,B.begin _,B.begin _⟩⟩⟩

end Both
end
end GSH.Mixed.Hot.Archive
