module

public import GSH.Bidding.Admitted

@[expose] public section

/-! The immutable comparison catalogue includes each nonempty
declaration separately, even a mated one. It also includes
every actual unlike pair. Equal orientations do not interleave. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}

def RawSlot (L : Nat) (t : Incidence.Program A M V D b Aux g.d)
    (a c : PortRef A M V D b Aux g.d) :=
  (a.Known L t ∧ a=c) ∨ a.Mate c L t

def index (a c : PortRef A M V D b Aux g.d) :=
  3*a.output+(a.item c).goal.sign.val

theorem actual (k : a.Own c L t) : RawSlot L t a c :=
  k.imp (fun h => ⟨h.1.1.1,h.2⟩) id

namespace RawSlot
variable (e : RawSlot L t a c) (f : RawSlot L t l m)
include e

theorem ends : a.Known L t ∧ c.Known L t ∧ a.output≤c.output := by
  rcases e with ⟨k,rfl⟩|m
  · exact ⟨k,k,Nat.le_refl _⟩
  have := m.positions
  have := m.2.1.long
  exact ⟨m.1,m.2.1,by omega⟩

theorem partners (pos : 0<L) :
    (a.item c).goal.back=c.back ∧ (a.item c).goal.ahead=a.ahead := by
  rcases e with ⟨k,rfl⟩|m
  · rw [PortRef.item,ite_eq_left rfl]
    exact a.saved.partners k.long.2.2 _ _
  exact PortRef.Own.partners (.inr m) pos

theorem paired (_pos : 0<L) (sign : (a.item c).goal.sign=2) :
    a.Own c L t := by
  rcases e with ⟨k,rfl⟩|m
  · rw [PortRef.item,ite_eq_left rfl] at sign
    obtain ⟨x,y⟩ : a.kind.left ∧ a.kind.right := by
      cases g : a.kind <;> rw [g] at sign <;> first
      | exact ⟨rfl,rfl⟩
      | exact False.elim ((show (0:Fin 3) ≠ 2 by decide) sign)
      | exact False.elim ((show (1:Fin 3) ≠ 2 by decide) sign)
    refine .inl ⟨⟨⟨k,?_⟩,?_⟩,rfl⟩
    · rintro ⟨b,w⟩
      rw [w.roles.2.2.1] at x
      contradiction
    rintro ⟨b,w⟩
    rw [w.roles.2.1] at y
    contradiction
  exact .inr m

theorem same_one (pos : 0<L) (sign : (a.item c).goal.sign≠2) : a=c := by
  rcases e with ⟨_,rfl⟩|m
  · rfl
  rw [PortRef.item,ite_eq_right (Nat.ne_of_lt (m.order pos))] at sign
  exact (sign rfl).elim

include f

theorem unique (large : 3*g.d<L) (eq : index a c=index l m) : a=l ∧ c=m := by
  unfold index at eq
  have start := e.ends.1.same f.ends.1 (by omega) (by omega)
  subst l
  refine ⟨rfl,?_⟩
  by_cases s : (a.item c).goal.sign=2
  · exact (e.paired (by omega) s).unique large (f.paired (by omega) (by omega))
  exact (e.same_one (by omega) s).symm.trans (f.same_one (by omega) (by omega))

theorem strict (large : 3*g.d<L) (lt : index a c<index l m)
    (eq : (a.item c).goal.sign=(l.item m).goal.sign) : c.output<l.output := by
  unfold index at lt
  rw [eq] at lt
  have early : a.output<l.output := by omega
  by_cases s : (a.item c).goal.sign=2
  · exact (e.paired (by omega) s).apart large (f.paired (by omega) (eq.symm.trans s)).start early
  rwa [←e.same_one (by omega) s]

end RawSlot
end
end GSH.Bidding
