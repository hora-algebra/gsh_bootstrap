module

public import GSH.Ashore.Restored

@[expose] public section

/-!
Hard left-only births can use any fixed initial request.
All other hard births use a separate post, selected at the
right endpoint by its own donor.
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

abbrev Germ (φ : Calibration.Phase G₀ length μ P) :=
  Fin (3*e.early.d.toNat+1) → Geom.Kind → Highlights.Alphabet k s b → φ.Post → φ.step.read.C.Prefix

def policy (φ : Calibration.Phase G₀ length μ P) (germ : φ.Germ) :
    Wake.Request φ.step.read φ.Post :=
  fun i kind payload post => if kind.right then φ.load post else germ i kind payload post

variable (germ : φ.Germ)

def continued (W : LowSite K₂ w₁ B₀)
    (f : Defaults D M V) (state : φ.step.read.Display) :=
  W.slice.resume T (Highlights.port N' s f b R₂ w₁)
    (Wake.port length φ.step.read (φ.policy germ)).gate state

theorem honest {l w : N'.Arm} {state : φ.step.read.Display}
    (h : W.Issued φ.inlet α₀ ω₀ (φ.save (continued germ W f state).1)
      (W.entranceData,state,extra) l w)
    (target : ω₀.now=(continued germ W f state).2) :
    h.Honest (φ.policy germ) f φ.reading := by
  unfold LowSite.Issued.Honest LowSite.Issued.output
  rw [h.toDelivered.right_title]
  exact ⟨target,fun i kind payload rh => by
    unfold policy
    erw [ite_eq_left rh]
    exact φ.saved _⟩

end Calibration.Phase
end
end GSH.Fixture

