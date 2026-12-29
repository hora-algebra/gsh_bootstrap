module

public import GSH.Mooring.Adjacent

@[expose] public section

/-!
In the nonagreeing cases both marks are active, the main
records have no remaining hidden names, and the two panels
are either identical or paired. The right endpoint, including
its external state, is consistent with the raw splice.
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

variable {W : LowSite (P.control N reserve letter) w₁ B₀}
variable {ω : Incidence.Closing D M V} {post : k.post} {title : Y}

namespace LowSite

namespace Issued
variable (h : W.Issued start α ω post title l w)

variable {a₃ : Nat}

variable {B₃ : Barrier} {W' : LowSite (P.control N reserve letter) w₂ B₃}
    {α' : k.Opening} {ω' : Incidence.Closing D M V} {post' : k.post} {title' : Y}
    {w' : N.Arm}
    (h' : W'.Issued start α' ω' post' title' l' w')
open CountClock.Machine

local notation "actual" => h.trial.join z₁ z₂
local notation "part" => h.trial.resume z₁

open Geom Geom.Tape
variable {C₀ : Code A M} {h₀ : Nat}
    {A₀ : Almanac T (P.chart N reserve letter) s C₀ h₀ (Highlights.Alphabet k s b)}

def Apart (s : GSH.Sites.Scale) (f : Defaults D M V) (b h₀ : Nat)
    (z₁ z₂ : Word A) :=
  let raw₀ := h.trial.join z₁ z₂
  let land := h.trial.resume z₁
  let o := Highlights.labels N s f b R₀
  let t := Geom.Control.project K₀ raw₀ T o
  ∃ B Q, Trial.WestLow K₀ raw₀ h.trial.a (block W l w) B ∧
    Trial.EastLow K₀ raw₀ h'.trial.b land (block W' l' w') Q ∧
    h.Revealed B ∧ h'.Activated raw₀ z₂ Q land ∧
    ((∃ (Z Z' : Panel K₀ raw₀ T t) (c₀ : Nat),
      PanelRead.Adjoining k B Q o Z Z' h₀ c₀ α h'.closing) ∨
    (B=Q ∧ l.tag≠w'.tag ∧ ∃ Z : Panel K₀ raw₀ T t,
      PanelRead.Double k B o Z h₀ α h'.closing))

theorem classify (fit : Almanac.Sufficient k.lens A₀)
    (f : Defaults D M V)
    (size : h₀≤80*(ground N reserve).base)
    (pads : Iter (R₀).pad z₁)
    (view : Trial.East R₀ h'.trial z₂)
    (cov : Geom.OffsetCovariant R₀) :
    h.Apart h' s f b h₀ z₁ z₂ ∨
    (∃ Z, Trial.WestLow K₀ actual h.trial.a (block W l w) Z ∧
      Trial.EastLow K₀ actual h'.trial.b part (block W' l' w') Z ∧ l.tag=w'.tag) := by
  have data := PanelRead.area P N reserve letter s f b
  obtain ⟨B,Q,west,east,how⟩ :=
    data.spliced_low fit size rfl pads view cov h.asLeft h'.asRight
  rcases how with alt|⟨rfl,diff,alt⟩|⟨rfl,equal,_⟩
  · obtain ⟨Z,Z',c₀,alt⟩ := alt
    obtain ⟨x,y⟩ := h.adjacent h' s f b cov view west east alt.pair.middle
    exact .inl ⟨B,Q,west,east,x,y,.inl ⟨Z,Z',c₀,alt⟩⟩
  · obtain ⟨x,y⟩ := h.together h' s f b cov view west east diff
    exact .inl ⟨B,B,west,east,x,y,.inr ⟨rfl,diff,alt⟩⟩
  exact .inr ⟨B,west,east,equal.same⟩

end Issued
end LowSite
end
end GSH.Fixture

