module

public import GSH.Mooring.Cases

@[expose] public section

/-!
Reduction of all physical low-to-low contacts to the two
ordinary paired cases. The exceptional case with agreeing
tags is resolved by the recorded reader crossing.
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

variable {length : Nat}
    {G₀ : Hot.Agenda T p (Highlights.Alphabet k s b) Keys Origins Fields e.early.d.toNat}
    {δ₀ : (G₀.queries length).Reader} {ask : Wake.Request δ₀ k.post}
    {feed : Y → δ₀.Display}

variable {J₀ : Wake.Source length δ₀ k.post}

namespace Fed
variable {h} (d₀ : h.Fed J₀ ask f feed)
    {m₀ : Wake.Target G₀ k.post}
include d₀

variable {B₃ : Barrier} {W' : LowSite (P.control N reserve letter) w₂ B₃}
    {α' : k.Opening} {ω' : Incidence.Closing D M V} {post' : k.post} {title' : Y}
    {w' : N.Arm} {J₁ : Wake.Source length δ₀ k.post}
    {h' : W'.Issued start α' ω' post' title' l' w'}

open Geom Geom.Tape
variable {C₀ : Code A M} {h₀ : Nat}
    {A₀ : Almanac T (P.chart N reserve letter) s C₀ h₀ (Highlights.Alphabet k s b)}
local notation "actual" => h.trial.join z₁ z₂

theorem low (d₁ : h'.Fed J₁ ask f feed)
    (fit : Almanac.Sufficient k.lens A₀)
    (size : h₀≤80*(ground N reserve).base)
    (fits : Fits k s) (div : Y₀.m∣r.W.toNat) (prepared : Hot.Prepared Y₀ T δ₀)
    (pads : Iter (R₀).pad z₁)
    (view : Trial.East R₀ h'.trial z₂)
    (sound : J₀.Sound ask m₀ (Geom.Control.project K₀ actual T
      (Highlights.port N s f b R₀ actual))) :
    h.Apart h' s f b h₀ z₁ z₂ ∨
    Hot.Certification Aux Y₀ (G₀.transfer (Wake.port length δ₀ ask))
      h.trial.side h'.trial.side m₀ (h'.birth ask f feed z₂) := by
  have cov : Geom.OffsetCovariant R₀ := P.covariant N reserve letter
  rcases h.classify h' fit f size pads view cov with alt|⟨Z,west,east,same⟩
  · exact .inl alt
  exact .inr (d₀.matched d₁ fits div prepared view cov west east same sound)

end Fed
end Issued
end LowSite
end
end GSH.Fixture

