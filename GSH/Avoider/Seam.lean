module

public import GSH.Avoider.Alignment

@[expose] public section

/-!
At a seam the receiving chart uses a fictitious origin. The true
position need not be known or even a translate of that origin.
Common identifies precisely the replacements that suffice there.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {C F : Chart d M V} {T : Action α M V}
  {t l z b p q x y i j k θ : Nat} {e : Bool} {W : Forecast}
  {P Q U Z : Probe V} {r : Prior M V}

structure Common (C F : Chart d M V) (t b l : Nat) (P U : Probe V) : Prop where
  small : C.site P.pos
  full : F.site U.pos
  raw : b≤C.endAt P.pos
  start : l≤C.theta P.pos+d.lead
  tick : C.theta P.pos+t=F.theta U.pos
  signal : C.signal P.pos=F.signal U.pos
  history : P.seen=U.seen
  data : P.x=U.x

namespace Valid
variable (ok : C.Valid)
include ok

theorem aim_late {s : Packet} (h : C.aim θ s q) :
    θ+d.lead≤q := by
  have site := (ok.crossing θ s.bit).1
  have raw := C.above (ok.crossing θ s.bit)
  have := ok.progresses site (s.depth-1)
  have := (ok.target (ok.point site (s.depth-1)) h.1).2.1
  have : d.lead≤d.G := by have := d.scale; unfold Scale.lead Scale.G; omega
  omega

theorem residual_late (site : C.site P.pos) (h : C.residual P r q) :
    C.theta P.pos+d.lead≤q := by
  have := (ok.target (ok.point site _) h.1.1).2.1
  have first := C.above (ok.crossing (C.theta P.pos) (C.bit P.pos))
  change C.theta P.pos+d.G≤C.orbit P.pos 1 at first
  have := ok.ordered site (show 1≤r.remaining.val+1 by omega)
  have : d.lead≤d.G := by have := d.scale; unfold Scale.lead Scale.G; omega
  omega
end Valid

namespace Common
variable (a : Common C F t b l P U)
include a

theorem instruction : C.instruction P=F.instruction U := by
  unfold Chart.instruction
  rw [a.signal]

theorem bit : C.bit P.pos=F.bit U.pos := by
  unfold Chart.bit
  rw [a.signal]

theorem gate : C.gate P ↔ F.gate U := by
  unfold Chart.gate
  rw [a.instruction,a.history]

theorem endAt : C.endAt P.pos+t=F.endAt U.pos := by
  unfold Chart.endAt
  have := a.tick
  omega

theorem lower : l+t≤F.theta U.pos+d.lead := by
  have := a.start
  have := a.tick
  omega
end Common

namespace Link
variable (h : Link C F t b l z)
include h

theorem ordinary (site : C.site P.pos) (lo : l≤P.pos) (hi : P.pos<z) :
    Common C F t b l P (P.offset t) := by
  have := h.observed
  have := h.small.tick _ site
  exact ⟨site,(h.sites _ lo (by omega)).mp site,
    by unfold Chart.endAt; omega,by omega,h.clocks _ lo hi site,
    h.signals _ lo hi site,rfl,rfl⟩

theorem jump (a : Common C F t b l P U) (hi : q≤z) :
    C.jump P q ↔ F.jump U (q+t) := by
  unfold Chart.jump
  rw [a.gate,h.aim a.start hi,h.covered a.start hi,a.tick,a.instruction,a.bit]

theorem residual (a : Common C F t b l P U) (hi : q≤z) :
    C.residual P r q ↔ F.residual U r (q+t) := by
  have aligned := h.advances a.start (C.bit P.pos) r.remaining.val
  rw [a.tick] at aligned
  have first := h.located (k:=r.packet.rank) aligned.small aligned.full
    aligned.low aligned.pair hi
  rw [C.move,a.bit,F.move] at first
  unfold Chart.residual
  rw [first,a.instruction,h.covered a.start hi,a.tick,a.bit]

theorem cargo (T : Action α M V) (a : Common C F t b l P U)
    (fromEnd : C.endAt P.pos≤q) (hi : q≤z) :
    C.cargo T P.pos q=F.cargo T U.pos (q+t) := by
  unfold Chart.cargo
  rw [a.signal,h.products _ _ a.raw fromEnd hi,a.endAt]

theorem pay (T : Action α M V) (a : Common C F t b l P U)
    (dest : C.site q) (lt : P.pos<q) (hi : q≤z) :
    (C.pay T P q).offset t=F.pay T U (q+t) := by
  have raw := h.small.after a.small dest lt
  unfold Probe.offset Chart.pay Chart.send
  simp only [a.instruction,a.data,h.cargo T a raw hi,a.signal,h.products _ _ a.raw raw hi,a.endAt]

theorem settle (T : Action α M V) (a : Common C F t b l P U)
    (dest : C.site q) (lt : P.pos<q) (hi : q≤z) :
    (C.settle T P r q).offset t=F.settle T U r (q+t) := by
  have raw := h.small.after a.small dest lt
  unfold Probe.offset Chart.settle Chart.send
  simp only [a.data,h.cargo T a raw hi]

theorem regular (T : Action α M V) (a : Common C F t b l P U)
    (hi : C.next P.pos≤z) :
    (C.regular T P).offset t=F.regular T U := by
  have link : C.next P.pos+t=F.next U.pos := by
    unfold Chart.next
    rw [←a.tick,←a.bit]
    exact (h.crossPair a.start _).le hi
  have site := (h.small.forward a.small).1
  have raw := h.small.after a.small site (h.small.progress a.small)
  unfold Probe.offset Chart.regular Chart.send
  simp only [a.history,a.instruction,a.data,h.cargo T a raw hi,link]

theorem jump_back (a : Common C F t b l P U) (hi : y≤z+t) (hit : F.jump U y) :
    ∃ q, l≤q ∧ q≤z ∧ y=q+t ∧ C.jump P q := by
  have := h.full.aim_late hit.2.1
  have := a.lower
  have eq : y-t+t=y := by omega
  exact ⟨y-t,by omega,by omega,eq.symm,(h.jump a (by omega)).mpr (by rwa [eq])⟩

theorem leap (T : Action α M V) (a : Common C F t b l P U)
    (room : P.pos+d.L/10≤z) (far : U.pos+d.L/10≤z+t) :
    (C.leap T P).offset t=F.leap T U := by
  rcases C.alternatives T P with ⟨q,yes,paid⟩|⟨no,plain⟩
  · obtain ⟨site,_,_,lo,cap⟩ := h.small.jumping a.small yes
    have := d.scale
    rw [paid,F.paid T ((h.jump a (by omega)).mp yes)]
    exact h.pay T a site (by omega) (by omega)
  have nowhere : ∀ y, ¬F.jump U y := by
    intro y hit
    have := (h.full.jumping a.full hit).2.2.2.2
    obtain ⟨q,_,_,_,bad⟩ := h.jump_back a (by omega) hit
    exact no q bad
  have short := h.small.bounded T a.small
  rw [plain] at short
  rw [plain,F.usual T nowhere]
  exact h.regular T a (Nat.le_trans (Nat.le_of_lt short) room)
end Link
end
end GSH.Avoider.Chart
