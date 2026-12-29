module

public import GSH.Mixed.Geom.MatchedLinks
public import GSH.Mixed.HHInput
public import GSH.Later.Signs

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
open Bidding Beacon Mix.Microscopic
variable {γ : Orbit.Lamp A} {Z₀ : D.E.Coarse γ.k}
    {a₁ a₂ c₁ c₂ d₀ d₁ : PortRef A M V D b Aux g.d}
    {h r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
    {log : Journal A M (Record D M V b Aux) g.d} {miss : Nat → Prop}
    {H₀ : Bidding.Screen t₀ L} {goal : D.Item}

variable {t₁ v₁ u₁ w₁ z₀ z₁ : Program A M V D b Aux g.d}
  {u₂ v₂ t₂ u₃ v₃ t₃ : Program A M V D b Aux g.d}
  {log' : Journal A M (Record D M V b Aux) g.d}
  {i₁ j₁ k₁ q₁ n₁ m₁ i₂ j₂ k₂ q₂ n₂ m₂ a' b' r₁ r₂ r₃ : Nat}
  {f₀ f₁ : Frame A M (Record D M V b Aux) g.d}
  {c₀ c₃ a₃ : PortRef A M V D b Aux g.d}
  {a₁' a₂' c₁' c₂' : PortRef A M V D b Aux g.d}

open GSH.Fixture

open Journal
variable {J₁ : Dispatching F₀} {E₁ : Ledger F₀}
    {path path' : Recall.Line} {z₃ z₄ : V}
    {hist hist' : Start p M V} {cache cache' : Stored p M V}
    {r₃' : Nat} {G : Board K H (Record D M V b Aux) g.d}


/-- A modest physical landmark, 500 actual visits after the high visit.
Here all expenses are in units of the charged clock. -/
structure Shore (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (q r : Nat) : Prop where
  successor : Attend (F.changed w) ((F.changed w).next q)
  reached : Attend (F.changed w) r
  travel : (F.changed w).chart.step ((F.changed w).next q) 499=r
  after : (F.changed w).next q≤r
  blockAt : block (F.changed w) r≤block (F.changed w) q+10000
  low : (F.line (erase w)).clock s.δ q+2500*s.δ≤(F.line (erase w)).clock s.δ r
  high : (F.line (erase w)).clock s.δ r≤(F.line (erase w)).clock s.δ q+1000000*s.δ

theorem shore_step (ready : Attend path q)
    (space : block path q+500<block path i) :
    ∃ r, Attend path (path.next q) ∧ Attend path r ∧ path.chart.step (path.next q) 499=r ∧
      path.next q≤r ∧ block path r≤block path q+10000 ∧ path.chart.step q 500=r := by
  obtain ⟨yes,n,eq⟩ := ready
  unfold block at space ⊢
  rw [path.visit eq yes] at space
  have h := (path.lt_label.mp (Nat.lt_of_le_of_lt (show n+500≤n+1+500 by omega) space)).2
  rw [Chart.step_add,eq] at h
  have start : Attend path q := ⟨yes,n,eq⟩
  have after : path.next q≤path.chart.step q 500 := path.chart.order_time (show 1≤500 by decide) _
  refine ⟨_,start.add (.one (Nat.lt_of_le_of_lt after h) rfl),
    start.add ⟨h,500,rfl⟩,?_,after,?_,rfl⟩
  · exact (path.chart.step_add q 1 499).symm
  rw [path.proceed eq rfl h];omega

theorem shore (wf : WellFormed L (erase log))
    (here : Attend (F₀.changed log) q) (paid : Pending log q)
    (room : block (F₀.changed log) q+500<block (F₀.changed log) i) :
    ∃ r, Shore F₀ log q r := by
  obtain ⟨r,a,c,d,dt,e,f⟩ := shore_step here room
  have f : (F₀.line (erase log)).chart.step q 500=r :=
    ((paid.after _).orbit (Nat.le_refl q) 500).symm.trans f
  have live : (F₀.line (erase log)).chart.step q 500 < (F₀.line (erase log)).bound :=
    f.symm ▸ (show r<(F₀.line (erase log)).bound from c.1)
  have low := (F₀.measured _ wf).interval_low here.alive.2 live
  have high := (F₀.measured _ wf).interval_high_live live
  rw [f] at low high
  exact ⟨_,a,c,d,dt,e,by omega,by omega⟩

end
end GSH.Relocation


