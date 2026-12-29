module

public import GSH.Ashore.Policy
public import GSH.Ashore.Actual

@[expose] public section

/-!
At every low trial an offer can carry its actual entering
display and its hard restart data. The low tags remain under
the caller's control up to the fixed bound on forbidden names.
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

variable (germ : φ.Germ)

theorem truthful (W : LowSite K₂ w₁ B₀)
    (small : length≤80*(ground N' reserve).base)
    (J₀ : Wake.Source length φ.step.read φ.Post)
    (f : Defaults D M V) (reached : Wake.Before length J₀.used
      (W.slice.left T (Highlights.port N' s f b R₂ w₁)))
    (α₀ : k.Opening) (ω₀ : Incidence.Closing D M V) (extra : Y) :
    let state := J₀.enters T (φ.policy germ) (W.slice.left T
      (Highlights.port N' s f b R₂ w₁))
    let result := continued germ W f state
    let ω := {ω₀ with now := result.2}
    N'.Supply fun i => ∃ l w, l.tag=i ∧
      ∃ h : W.Issued φ.inlet α₀ ω (φ.save result.1) (W.entranceData,state,extra) l w,
        h.Fed J₀ (φ.policy germ) f φ.reading ∧ h.Honest (φ.policy germ) f φ.reading := by
  intro state result ω
  apply (choices W α₀ ω result.1 state extra).mono
  rintro i ⟨l,w,h,u⟩
  exact ⟨l,w,h,u,⟨small,reached,rfl⟩,honest germ u rfl⟩

theorem realize (W : LowSite K₂ w₁ B₀)
    (enough : 9<c) (small : length≤80*(ground N' reserve).base)
    (J₀ : Wake.Source length φ.step.read φ.Post)
    (f : Defaults D M V) (reached : Wake.Before length J₀.used
      (W.slice.left T (Highlights.port N' s f b R₂ w₁)))
    (α₀ : k.Opening) (ω₀ : Incidence.Closing D M V) (extra : Y) :
    ∃ state l w,
      let result := continued germ W f state
      let ω := {ω₀ with now := result.2}
      ∃ h : W.Issued φ.inlet α₀ ω (φ.save result.1) (W.entranceData,state,extra) l w,
        h.Fed J₀ (φ.policy germ) f φ.reading ∧ h.Honest (φ.policy germ) f φ.reading := by
  obtain ⟨_,l,w,_,h,u⟩ := (truthful germ W small J₀ f reached α₀ ω₀ extra).first enough
  exact ⟨_,l,w,h,u⟩

end Calibration.Phase
end
end GSH.Fixture

