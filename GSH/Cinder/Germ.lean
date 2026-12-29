module

public import GSH.Cinder.Refinement
public import GSH.Ashore.Policy

@[expose] public section

/-!
A hard left-only receipt supplies the exact synthetic history,
not just an observationally equivalent representative.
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
variable {q : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

open Mixed.Cold
variable {B₁ B₂ : Geom.Group A} {F₁ F₂ : Geom.Run A}
    {p₁ p₂ : Geom.Prior} {a₁ a₂ : Nat} {w₁ w₂ : Word A}

local notation "R₀" => P.chart N reserve letter
local notation "K₀" => P.control N reserve letter

variable {Keys Origins Objects Fields : Type}
variable {I : Inquiry (Geom.Symbol A M (Highlights.Alphabet k s b) e.early.d.toNat) Fields V}
variable {reader : I.Reader} {door : Interface reader k.post}
variable {f : Defaults D M V}
variable {Y₀ : Meter (P.control N reserve letter)}
variable {start : Y → Entrance e.early.d.toNat}
variable {readout : Y → reader.Display}




variable {Q₁ Q₂ Z : Geom.Group A} {z₁ z₂ : Word A}
    {L₁ L₂ : Trial.Cut A}

variable {B₀ : Barrier}

namespace Calibration.Phase

variable {Fields Keys Origins : Type} {length : Nat} {μ : Products M}
    {G₀ : Hot.Agenda T p (Highlights.Alphabet k s b) Keys Origins Fields e.early.d.toNat}
    {φ : Calibration.Phase G₀ length μ P}
    {N' : φ.System Y c}
    {W : LowSite (φ.area.control N' reserve letter) w₁ B₀}

variable {ask : Wake.Request φ.step.read φ.Post}
    {J₀ : Wake.Source length φ.step.read φ.Post}
    {α₀ : k.Opening} {ω₀ : Incidence.Closing D M V}
    {post₀ : φ.step.read.C.Prefix} {extra : Y}

local notation "K₂" => φ.area.control N' reserve letter
local notation "R₂" => φ.area.chart N' reserve letter

variable (strong : φ.special)

def germ (strong : φ.special) : φ.Germ :=
  fun i _ record post => φ.step.read.C.act
    ((⟨φ.enlarged.palette strong.1 post,i,record⟩ : Range k s b).script T length)

abbrev restore (strong : φ.special) :=
  Wake.port length φ.step.read (φ.policy (germ strong))

theorem script_restored (r : Range k s b) (u : Geom.Kind) (no : u.right=false)
    (ok : r.Proper) :
    (restore strong).witness r.trim u r.record (φ.enlarged.paint r.pattern)=
      r.script T length := by
  have atSlot : (restore strong).request r.trim u r.record
      (φ.enlarged.paint r.pattern)=φ.step.read.C.act (r.script T length) := by
    change φ.policy (germ strong) _ _ _ _=_
    rw [policy,ite_eq_right (by simp [no]),germ,First.recover_pattern]
  have legal : (restore strong).ad.Admits φ.step.read r.trim
      ((restore strong).request r.trim u r.record (φ.enlarged.paint r.pattern)) :=
    ⟨r.script T length,r.legal T length ok,atSlot.symm⟩
  exact strong.2 _ _ (((restore strong).admissible legal).trans atSlot)

end Calibration.Phase
end
end GSH.Fixture

