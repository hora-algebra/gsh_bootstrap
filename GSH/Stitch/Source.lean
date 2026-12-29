module

public import GSH.Wake.Assigned

@[expose] public section

/-!
The part already consumed, and the assigned display there,
are sufficient to transport an incoming receipt through a
later low opening. Their formal witnesses need not be shared.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.Geom Mixed.Cold Avoider
variable {A M V D I P : Type} {d L : Nat}
    {T : Action A M V} {q : Inquiry (Symbol A M D d) I V}
    {c : q.Reader} {z : c.Display} {u : Wire A M D P d}
    {v : Geom.Tape A M D d} {f : Geom.Frame A M (D × P) d}
    {i : Fin (3*d+1)}

namespace Wake

open Hot
variable {Keys Origins Fields : Type} {p : PacketSpec.Param}
    {G : Hot.Agenda T p D Keys Origins Fields d}
    {ρ : (G.queries L).Reader} {a : Request ρ P}
    {r : ρ.Display}


structure Source (L : Nat) (c : q.Reader) (P : Type) where
  used : Wire A M D P d
  state : c.Display
  valid : Supported L c state

namespace Source

def root (L : Nat) (c : q.Reader) (P : Type) (x : V) : Source L c P :=
  ⟨[],(c.C.start,x),(start L c x 0).supported⟩

def enters (J : Source L c P) (T : Action A M V) (ask : Request c P)
    (past : Wire A M D P d) :=
  (port L c ask).gate.walk T J.state (past.drop J.used.length)

theorem advance (J : Source L c P) (T : Action A M V) (ask : Request c P)
    {past : Wire A M D P d} (proper : Tape.WellFormed L (past.drop J.used.length)) :
    Supported L c (J.enters T ask past) :=
  J.valid.walk T ask proper

def Sound (J : Source L ρ P) (a : Request ρ P)
    (m : Target G P) (t : Wire A M D P d) :=
  t=J.used++m.state.unread ∧
    ∃ previous, (G.transfer (port L ρ a)).seen m.toCursor previous ∧
      (ρ.C.act previous,m.value)=J.state

def genesis (G : Hot.Agenda T p D Keys Origins Fields d) (x : V) (t : Wire A M D P d) :
    Target G P :=
  ⟨⟨⟨.inr [],t⟩,fun _ => none⟩,x⟩

theorem initial (a : Request ρ P) (x : V) (ok : Tape.WellFormed L u) :
    (root L ρ P x).Sound a (genesis G x u) u :=
  ⟨rfl,[],G.admitted (port L ρ a) ok (History.nil L) rfl,rfl⟩

end Source
end Wake
end
end GSH.Fixture

