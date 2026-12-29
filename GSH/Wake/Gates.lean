module

public import GSH.Voucher.Armed
public import GSH.Mixed.Delays

@[expose] public section

/-!
Reset by an external prescription on the right when its
requested control has a witness respecting the displacement
bound. The default origin is always admissible.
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


abbrev Request (c : q.Reader) (P : Type) :=
  Fin (3*d+1) → Geom.Kind → D → P → c.C.Prefix

def port (L : Nat) (c : q.Reader) (a : Request c P) : Handoff L c P where
  ad := portAdmission A M D d L
  sound := fun _ _ h => h.1
  request := a

def Supported (L : Nat) (c : q.Reader) (z : c.Display) :=
  ∃ t, History L t ∧ c.C.act t=z.1

def Ready (L : Nat) (c : q.Reader) (i : Fin (3*d+1)) (z : c.Display) :=
  (portAdmission A M D d L).Admits c i z.1

theorem Ready.supported (ok : Ready L c i z) : Supported L c z := by
  obtain ⟨t,a,h⟩ := ok
  exact ⟨t,a.1,h⟩

theorem start (L : Nat) (c : q.Reader) (v : V) (i : Fin (3*d+1)) :
    Ready L c i (c.C.start,v) := Admission.empty _ _ _

end Wake
end
end GSH.Fixture

