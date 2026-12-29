module

public import GSH.Relocation.Translated
public import GSH.Settling.Span
public import GSH.Later.Agreement

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}

open Terminal Startup
variable {J I Z : Type} {γ : Orbit.Lamp A} {c₀ : Nat}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N}
    {ν : Int} {table₀ : Record D M V b Aux → GSH.Intervals.Table s S}

namespace Link
variable (h : Link F₀ t₀ v₀ u₀ n m i i' fore aft)
include h

theorem carries (ok : Authorized F₀ S (desk F₀ B table₀ ν) t₀ i x q ψ φ post msg)
    (laws : Laws T) (lo : 12≤fore) (big : 1≤p.L.H)
    (hi : 3000*p.L.H+2100≤aft)
    (pay : q+m=q'+n) (code : post=none ↔ post'=none) :
    Authorized F₀ S (desk F₀ B table₀ ν) u₀ i' ((F₀.line u₀).next i') q' ψ φ post' msg ∧
    F₀.anchor S (desk F₀ B table₀ ν) t₀ i+m=F₀.anchor S (desk F₀ B table₀ ν) u₀ i'+n := by
  have after := (Settling.live_after ok.route big).1
  have metric := F₀.measured _ h.old
  have c := Settling.spend ok.route metric
  have d := metric.cost_high ok.valid.2.1.1
  rw [ok.next] at d
  have enough := Nat.mul_le_mul_right s.δ hi
  rw [Nat.add_mul] at c enough
  obtain ⟨j,last,past,eq,site,_⟩ := h.extend (q:=q) (by omega)
  obtain ⟨fresh,e⟩ := shortened ok laws (Startup.prompt _ _ _ _ laws)
    h.past.old past eq site (by omega) (by omega)
  rw [e]
  exact translated fresh h.past (h.long (by omega)) h.pos
    (h.past.retains h.pos (h.long lo) B table₀ ν) pay after code

end Link

end
end GSH.Relocation
