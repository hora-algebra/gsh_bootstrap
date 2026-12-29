module

public import GSH.Tether.Palette

@[expose] public section

/-!
Build the whole control payload, including the external hard
reset. A same-tag receipt recovers the payload on every
compatible true support.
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

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

open Mixed.Cold
variable {B₁ B₂ : Geom.Group A} {F₁ F₂ : Geom.Run A}
    {p₁ p₂ : Geom.Prior} {a₁ a₂ : Nat} {w₁ w₂ : Word A}

local notation "R₀" => P.chart N reserve letter
local notation "K₀" => P.control N reserve letter


namespace Highlights
variable (N : r.System Y c) (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)

def pair {d : Nat} (q m : Int) (ph : Motif A d) : Alphabet k s b × k.post :=
  (capture N s f b q m,(Reading.direct N m).assign ph)

def recover {d : Nat} (q : Int) (w : N.Arm) (ph : Motif A d) : Alphabet k s b × k.post :=
  (project N s f b q w,(Reading.receipt N w).assign ph)

def motif {g : RawScale} (R : Raw A g) (F : Geom.Run A) : Motif A g.d :=
  (Geom.clamp g.d F.q,F.phase R)

def port {g : RawScale} (R : Raw A g) : Payload A (Alphabet k s b) k.post :=
  fun _ F _ => pair N s f b F.q (F.count R) (motif R F)

theorem first {g : RawScale} (R : Raw A g) (u : Word A) (F : Geom.Run A)
    (p : Geom.Prior) :
    (port N s f b R u F p).1=labels N s f b R F p := rfl

theorem pair_mod {d : Nat} (q m : Int) (ph : Motif A d) :
    pair N s f b q (m%N.s.period) ph=pair N s f b q m ph := by
  rw [pair,pair,periodic,Reading.direct_mod]

variable {N s} {l w : N.Arm}

theorem verify (fits : Fits k s) (h : N.Pair l w) (right : N.low w.tag)
    (eq : m=l.face.sum N.s w.face z) (q : Int) {d : Nat} (ph : Motif A d) :
    pair N s f b q m ph=recover N s f b q w ph :=
  Prod.ext (recovered f b fits h right eq q)
    (congrArg (fun r => Reading.assign r ph) (Reading.paid h eq))

end Highlights

namespace LowMatch
variable (h : LowMatch P N reserve letter w w₁ w₂ a₁ a₂ F₁ F₂ p₁ p₂)
include h

theorem payload (fits : Fits k s) (f : Defaults D M V) (b : Nat) :
    Highlights.port N s f b R₀ w₁ F₁ p₁=Highlights.port N s f b R₀ w₂ F₂ p₂ :=
  Prod.ext (h.labels fits f b) (by
    change (Reading.direct N (F₁.count R₀)).assign (Highlights.motif R₀ F₁)=
      (Reading.direct N (F₂.count R₀)).assign (Highlights.motif R₀ F₂)
    rw [h.paired.raw,Highlights.motif,Highlights.motif,h.tails.pair.period,h.tails.phase])

end LowMatch

namespace Agreed
variable {start : Y → Entrance e.early.d.toNat}
    (h : Agreed P N reserve letter w a₁ w₁ B₁ p₁ start)
include h

theorem payload (fits : Fits k s) (f : Defaults D M V) (b : Nat) :
    Highlights.port N s f b R₀ w₁ B₁.run p₁=Highlights.recover N s f b B₁.run.q w
      (Highlights.motif R₀ B₁.run) := by
  obtain ⟨l,z,u,_,eq,_⟩ := h.offers
  exact Highlights.verify f b fits u h.low eq _ _

theorem large : 200≤(R₀).top (B₁.run.count R₀) := by
  rw [Area.turn]
  have := h.age
  omega

end Agreed
end
end GSH.Fixture

