module

public import GSH.Optics.Pictures

@[expose] public section

/-!
The payload of a raw closing is available uniformly even when
the incident pair is absent. Defaults and the separate auxiliary
table need no calibration by the count machine.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

def origin (b : Nat) (γ : k.Label) : Incidence.Origin b V :=
  ⟨⟨min (2*b) (γ.lead+b).toNat,by omega⟩,(S.west γ.tag).2⟩

theorem origin_offset (h : k.cap≤b) (γ : k.Label) :
    (origin b γ).offset=γ.lead := by
  have := k.room
  have := k.bottom.xn
  have p : γ.reach.val < (2*k.Z).toNat+1 := γ.reach.isLt
  unfold origin Incidence.Origin.offset Wiring.Record.lead
  simp only
  omega

theorem origin_claim (b : Nat) (γ : k.Label) :
    (origin b γ).claim=(S.west γ.tag).2 := rfl

structure Defaults (D : Beacon.Ports U n) (M V : Type) where
  left : Incidence.Opening D V
  right : Incidence.Closing D M V

namespace Reading
variable (v : Reading k) (b : Nat) (q : Int)

def suffix :=
  match v.names.left,v.names.right with
  | some _,none => some (k.lens.display b q v.brief v.residue)
  | _,_ => none

def prefixAge :=
  match v.names.left,v.names.right with
  | none,some β =>
    if v.signed=some (-1) ∨ (v.signed=none ∧ v.issued=none) then none
    else some (k.lens.display b q v.signed (v.residue-k.vcode β))
  | _,_ => none

def fromLabel :=
  match v.names.left,v.names.right with
  | none,some _ => v.issued.map (origin b)
  | _,_ => none

def payload (f : Defaults D M V) (t : Aux) : Incidence.Record D M V b Aux :=
  ⟨v.names.left.getD f.left,
    (v.names.right.map Prod.fst).getD f.right,
    v.suffix b q,v.prefixAge b q,v.fromLabel b,t⟩

end Reading
end
end GSH.Fixture

