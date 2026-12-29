module

public import GSH.Wake.Reach

@[expose] public section

/-!
Assign the post at an actual receiver by restoring the
display there. The history stored at the birth is independent
of the continuation.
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


def earlier (L : Nat) (c : q.Reader) (i : Fin (3*d+1)) (z : c.Display) :=
  ((portAdmission A M D d L).legal c i z.1).choose

theorem observed (L : Nat) (c : q.Reader) (i : Fin (3*d+1)) (z : c.Display) :
    History L (earlier L c i z) ∧ Tape.pending (earlier L c i z)≤i.val :=
  ((portAdmission A M D d L).legal c i z.1).choose_spec.1

theorem Ready.equal (ok : Ready L c i z) :
    c.C.act (earlier L c i z)=z.1 :=
  ((portAdmission A M D d L).legal c i z.1).choose_spec.2.trans
    ((portAdmission A M D d L).chosen c ok)

abbrev Target (_G : Hot.Agenda T p D Keys Origins Fields d) (P : Type) :=
  Hot.ContactMark A M V D P (Hot.Root A M D Origins d) Keys d

def berth (G : Hot.Agenda T p D Keys Origins Fields d)
    (L : Nat) (c : (G.queries L).Reader)
    (i : Fin (3*d+1)) (z : c.Display) (u : Wire A M D P d) :
    Target G P :=
  ⟨⟨⟨.inr (earlier L c i z),u⟩,fun _ => none⟩,z.2⟩

theorem visible (a : Request ρ P) (i : Fin (3*d+1)) (r : ρ.Display)
    (ok : Tape.WellFormed L u) :
    (G.transfer (port L ρ a)).seen (berth G L ρ i r u).toCursor (earlier L ρ i r) :=
  G.admitted (port L ρ a) ok (observed L ρ i r).1 rfl

end Wake
end
end GSH.Fixture

