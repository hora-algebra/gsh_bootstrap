module

public import GSH.PortSignal.Supply

@[expose] public section

set_option autoImplicit false
namespace GSH.Endorse
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall Incidence Beacon
open scoped Classical
noncomputable section

variable {A M V Aux E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j k a r q m h n b origin costs anchor : Nat}
    {U : Tables p} {D : Ports U n}
    {t u : Incidence.Program A M V D b Aux g.d}
    {l z w y e v l' z' e' w' : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {S : Bidding.Screen t L} {miss : Nat → Prop} {δ x x' : Int}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
open Bidding
open Mix.Residues
open Journal Hot
open GSH.Mixed.Cold.PortPack
variable {J₀ : Dispatching F} {E₀ : Ledger F}
    {log log' : Journal A M (Record D M V b Aux) g.d} {σ τ : RegisterState A M V D b Aux g.d}
    {hist : Replacement p} {l₀ : Nat} {χ : Color p}

namespace Prior

variable (app : Approach F log t r i i) (ca : Causal E₀) (visit : Attend (F.changed log) i)
include app ca visit

theorem early (time : r≤k) (before₀ : k<i) (live : Attend (F.changed log) k)
    (short₀ : block (F.changed log) i≤block (F.changed log) k+capacity p) :
    (listAt E₀ l₀ t i hist r).Old U 0 (E₀.voice.row (erase log) k) := by
  have age := Archive.before_visit visit before₀
  obtain ⟨done,_⟩ := app.next live time age
  have eq := ca app.ok app.donor app.same visit.alive live.alive done
  have near : neighbors F log (PortPack.budget p (l₀+3) E₀.radius) i k := by
    unfold neighbors PortPack.budget;omega
  have alive := app.live before₀ live (cost app.ok near)
  rw [←eq]
  exact ⟨_,.inl (.inr ⟨k,alive,rfl⟩),row ..⟩

theorem checked (c : ColumnsAt U 0 (Future.place (.high χ) i)
      (E₀.voice.column (erase log) i))
    (avoid : (listAt E₀ l₀ t i hist r).openTest U i χ) :
    Archive.allows E₀ hist log r i (E₀.announce log i) := by
  rw [E₀.high_at app.ok visit]
  have clear (x : Beacon.Past p) (ok : (listAt E₀ l₀ t i hist r).Old U 0 x) :
      ¬Beacon.Signed U x (E₀.voice.column (erase log) i) := by
    obtain ⟨y,mem,f⟩ := ok
    exact mt (same_signed f c).mpr (avoid _ mem)
  have win := (app.upstream ca (PortPack.budget p (l₀+3) E₀.radius)).prepared hist
  constructor
  · intro e f retained cap _
    have old := win.kept (Archive.entrance r f) ⟨e,f,retained,by omega,rfl⟩
    exact mt (Archive.signifies r f _).mpr (clear _ old)
  intro k after before v seen cap _
  rcases seen with ⟨live,rfl⟩|⟨z,z₀,rfl,rfl⟩
  · exact clear _ (early app ca visit after before live cap)
  have := Archive.before_visit visit before
  have near : neighbors F log (PortPack.budget p l₀ E₀.radius) i z.output := by
    unfold neighbors PortPack.budget;omega
  have e := clear _ (win.low z z₀ before (low_cost app.ok z₀ near)).2
  exact mt (same_signed z.norm_ok.row (show ColumnsAt U 0
    (E₀.voice.column (erase log) i) _ from rfl)).mpr e

end Prior

end
end GSH.Endorse
