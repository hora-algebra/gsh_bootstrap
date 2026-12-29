module

public import GSH.FineSignal.Agreement

@[expose] public section

set_option autoImplicit false
namespace GSH.FineSignal.Coupling
open Coarse Stages Multiple Ordinary
variable {L H : Type} {r δ : Int} {m d s k c : Nat}
variable {E : Fin s → Type} {U : Demand s}
variable {G : Dispatch E U δ k c} {S : Scale L H m r}
variable {P : Coupling G S d} {x y x' y' : P.Arm} {z v : Int}

/-- The physical error is measured before splitting into the two
clocks. Its only large term is a possible unit discrepancy in
the extension bit, worth one physical stride. -/
def Near (P : Coupling G S d) (x y : P.Arm) (Z : Int) :=
  ∃ j : Int, -1≤j ∧ j≤1 ∧ Close P.N r (P.physical x+P.physical y+P.D*j) Z

theorem splitNear {Z : Int} (h : P.left x) (g : P.right y) (n : P.Near x y Z) :
    Close P.A.W.N (r+1) (x.a+y.a) (Z/P.D) ∧
    Close S.N r (x.α+y.α) (Z%P.D) := by
  obtain ⟨j,l,w,near⟩ := n
  have sa := basic_signed h.2.1.1
  have sb := g.2.1.1
  obtain ⟨ε,lo,hi,eq⟩ := near
  rw [total,show x.α+y.α+P.D*(x.a+y.a)+P.D*j+ε=
      x.α+y.α+ε+P.D*(x.a+y.a+j) by grind] at eq
  obtain ⟨low,high⟩ := Pack.split P.dp eq
  have bound := Pack.carry P.dp S.A.pos sa sb lo hi
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt P.dp),Int.add_comm,Int.add_assoc] at high
  rw [Int.add_mul_emod_self_left] at low
  have div : S.N∣P.D := S.factor _
  refine ⟨⟨j+(x.α+y.α+ε)/P.D,by omega,by omega,high⟩,ε,lo,hi,?_⟩
  rw [←low,Int.emod_emod_of_dvd _ div]

theorem coarseMismatch {Z : Int} (h : P.left x) (g : P.right y) (diff : x.t≠y.t)
    (n : P.Near x y Z) (hz : Digit P.N Z) :
    P.original (Z/P.D) (Z%P.D) ∧
    P.A.read (Z/P.D)=some (P.A.label x.t,P.A.label y.t) := by
  obtain ⟨ang,fin⟩ := splitNear h g n
  obtain ⟨ε,lo,hi,a⟩ := ang
  have range : Digit P.A.W.N (Z/P.D) := by
    refine ⟨Int.ediv_nonneg hz.1 (Int.le_of_lt P.dp),?_⟩
    rw [Int.ediv_lt_iff_lt_mul P.dp,Int.mul_comm]
    exact hz.2
  rw [Int.emod_eq_of_lt range.1 range.2] at a
  obtain ⟨f,k⟩ := Place.cross (by have := S.A.pos;omega) (by have := P.room;omega)
    diff h.1 g.1 lo hi a.symm
  refine ⟨fun l hit => hit.2 ⟨_,k,?_⟩,f⟩
  exact Scale.detects h.2.1.2.1 g.2.1.2.1 fin hit.1

theorem fineMismatch {Z : Int} (h : P.left x) (g : P.right y)
    (eq : x.t=y.t) (diff : x.e≠y.e) (n : P.Near x y Z) :
    ∃ l k i, P.target x.t=.inl (l,k,i) ∧ P.picked (Z/P.D) (Z%P.D) l := by
  obtain ⟨ang,fin⟩ := splitNear h g n
  have l := h.2.1
  have q := g.2.1
  rw [←eq] at q
  have allowed := h.2.2
  unfold admissible at allowed
  cases e : P.target x.t with
  | inr p =>
    rw [e] at l q
    obtain ⟨a,b,_⟩ := Scale.fixed l q
    exact False.elim (diff (a.trans b.symm))
  | inl p =>
    rcases p with ⟨a,k,i⟩
    rw [e] at l q allowed
    refine ⟨a,k,i,rfl,Scale.direct l.2.1 q.2.1 diff fin,?_⟩
    rintro ⟨j,v,b⟩
    have top := Place.nested (P:=P.A) (by have := S.A.pos;omega)
      (by have := P.room;omega) ang.symm v
    rw [(angular h g eq).2.2.2.1] at top
    exact allowed ⟨_,top,b⟩

end GSH.FineSignal.Coupling
