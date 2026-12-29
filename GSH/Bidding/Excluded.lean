module

public import GSH.Bidding.Seam

@[expose] public section

/-! The near part of the qualification test. The journal can
be arbitrary before its unchanged aperture. The maintained
source and the anchor in the physical requests are distinct. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {P Q : Line} {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}
variable {K : Geom.Control R} {P₀ : Pins K} {word : Word A}
  {data : Run A → Geom.Prior → Record D M V b Aux}
  {start left right finish θ : Nat}
  {W : Timeline T R s C L (Record D M V b Aux)}

def viewAt (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (h anchor : Nat) :=
  shown (F.line t) s.δ h anchor

theorem Unpaid.starts (z : Unpaid F w r source (horizon h)) : r≤source := by
  rcases z.free with first|early
  · omega
  apply Nat.le_of_not_gt
  intro gt
  have b : block (F.changed w) source≤block (F.changed w) r :=
    (F.changed w).label_mono (Nat.le_of_lt gt)
  have := scale h
  omega

theorem secure (memory : Unpaid F w r source (horizon h))
    (site : (F.actual (Journal.erase w) memory.valid).Arrival source j θ
      ((F.line (Journal.erase w)).next source))
    (early : source≤j) :
    F.Guarded w source ((F.actual (Journal.erase w) memory.valid).offer j θ) := by
  refine ⟨⟨site.live,site.at_site⟩,?_,?_⟩
  · have := site.above
    unfold GSH.Sites.front at this
    omega
  rw [Almanac.changed,(memory.pending.after _).successor memory.starts]
  exact site.visible.after

def rejected (F : Almanac T R s C L (Record D M V b Aux))
    (Z : D.E.Coarse B.k) (w : Journal A M (Record D M V b Aux) g.d)
    (h source : Nat) :=
  ∀ a c : PortRef A M V D b Aux g.d, a.Own c L (Journal.erase w) → Nearby (F.changed w) h source a.output c.output →
    ¬ (F.pilots (B:=B) Z h).Qualified (horizon h) w a.output

theorem excluded (memory : Unpaid F w r source (horizon h)) (visit : Attend (F.changed w) source)
    (high : HighOrigin P₀ word data (F.actual (Journal.erase w) memory.valid)
      start left right finish source) (small : θ≤s.g)
    (site : (F.actual (Journal.erase w) memory.valid).Arrival source (K.coord word right) θ
      ((F.line (Journal.erase w)).next source))
    (whereAt : anchor=(F.actual (Journal.erase w) memory.valid).offer (K.coord word right) θ)
    (free : (screen F (Journal.erase w) (hidden P₀ word data T (Journal.erase w) left right)
      source anchor h).Clear (B:=B) (s:=s) (R:=R) Z (viewAt F (Journal.erase w) h anchor)
        source anchor (K.coord word right))
    (space : 10*B.k<s.δ) : rejected F (B:=B) Z w h source := by
  subst anchor
  have y := actual_axis memory.valid high small site
  exact fun a c own near => (y.ready h).clear memory visit (secure memory site high.endAt)
    (Int.ofNat_le.mpr high.endAt) free space own near

end
end GSH.Bidding
