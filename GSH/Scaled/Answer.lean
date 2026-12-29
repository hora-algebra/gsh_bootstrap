module

public import GSH.FineSignal.Create
public import GSH.Physical.Frame

@[expose] public section

/-!
Project the two different kinds of collision into the common
alphabet. A fine-only mismatch has a label with the same
projection on both sides. Equal contacts verify a proposed
answer depending only on the coarse tag.
-/
set_option autoImplicit false
namespace GSH.Scaled
open FineSignal Coarse Multiple Stages
open scoped Classical
variable {L H I : Type} {m d s f c : Nat} {r δ : Int}
    {E : Fin s → Type} {U : Demand s} {G : Dispatch E U δ f c}
    {S : Scale L H m r} {P : Coupling G S d}

structure Reading (P : Coupling G S d) (I : Type) where
  main : Alphabet E f → I
  fine : L → I
  tol : 100≤r

namespace Reading
variable (B : Reading P I)
def valid (t : P.T) :=
  ∀ l k i, P.target t=.inl (l,k,i) → B.fine l=B.main (P.A.label t)
def info (t : P.T) := B.main (P.A.label t)

noncomputable def combine (p : L → Prop) (a : Answer (Alphabet E f)) : Answer I :=
  if w : ∃ l, p l then some (B.fine w.choose,B.fine w.choose)
  else a.map (fun v => (B.main v.1,B.main v.2))

noncomputable def read (z : Int) : Answer I :=
  B.combine (P.picked (z/P.D) (z%P.D)) (P.A.read (z/P.D))

noncomputable def claim (t : P.T) : Answer I :=
  B.combine (fun l => S.proposed (S.view (P.target t)) l ∧
    ¬S.blocked P.project (G.proposed t false) l) (G.claim t)

variable {x y : P.Arm} {z : Int}

theorem agree (h : P.Lhs x) (g : P.Rhs y) (eq : P.Together x y) :
    Digit P.N (P.physical x+P.physical y) ∧
    B.read (P.physical x+P.physical y)=B.claim x.t ∧
    (P.extension x.t=true → P.physical x+P.physical y=P.D-1) := by
  obtain ⟨bounds,high,low⟩ := Coupling.legal h.1 g.1 eq
  refine ⟨bounds,?_,?_⟩
  · have e : P.picked (x.a+y.a) (x.α+y.α) =
        (fun l => S.proposed (S.view (P.target x.t)) l ∧
          ¬S.blocked P.project (G.proposed x.t false) l) :=
      funext (fun l => propext (Coupling.decided h.1 g.1 eq l))
    rw [read,claim,high,low,e,(Coupling.angular h.1 g.1 eq.1).2.2.1]
  · intro ext
    obtain ⟨a,b⟩ := Coupling.endpoint h g eq ext
    rw [Coupling.total,a,b,Int.mul_zero,Int.add_zero]

include B in
theorem near (n : Physical.Near P.N P.D (P.physical x) (P.physical y) z) :
    P.Near x y z ∧ Digit P.N z := by
  obtain ⟨j,ε,lb,ub,lo,hi,rfl⟩ := n
  have := B.tol
  refine ⟨⟨j,lb,ub,ε,by omega,by omega,?_⟩,Ordinary.rem P.np _⟩
  rw [Int.add_assoc (P.physical x+P.physical y),Int.emod_emod]

theorem cross (h : P.Lhs x) (g : P.Rhs y) (ok : B.valid x.t) (diff : ¬P.Together x y)
    (n : Physical.Near P.N P.D (P.physical x) (P.physical y) z) :
    B.read z=some (B.info x.t,B.info y.t) := by
  obtain ⟨nn,okz⟩ := B.near n
  by_cases e : x.t=y.t
  · have f : x.e≠y.e := fun u => diff ⟨e,u⟩
    obtain ⟨l,k,i,eq,w⟩ := Coupling.fineMismatch h.1 g.1 e f nn
    have some : ∃ l, P.picked (z/P.D) (z%P.D) l := ⟨_,w⟩
    rw [read,combine,dite_eq_left some,P.unique some.choose_spec w,ok _ _ _ eq,←e]
    rfl
  · obtain ⟨orig,re⟩ := Coupling.coarseMismatch h.1 g.1 e nn okz
    have none : ¬∃ l, P.picked (z/P.D) (z%P.D) l := fun ⟨l,a⟩ => orig l a
    rw [read,combine,dite_eq_right none,re]
    rfl

end Reading
end GSH.Scaled

