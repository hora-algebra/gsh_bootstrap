module

public import GSH.Mixed.Geom.FinalPanel
public import GSH.Mixed.Geom.SmoothLive

@[expose] public section

/-! The official last-bound rule supplies the aligned live
horizons for both sides. The projection of the west arm may
be terminated immediately at its raw contact. -/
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
variable {ok : Tape.WellFormed L t}
variable {t' : Incidence.Program A M V D b Aux g.d}
  {ok' : Tape.WellFormed L t'} {word' : Word A}
  {data' : Run A → Geom.Prior → Record D M V b Aux}
  {miss' : Nat → Prop} {source' anchor' left' right' : Nat}
  {a' c' m' : PortRef A M V D b Aux g.d}
  {u₀ : Panel K word T t} {u₁ : Panel K word' T t'}


theorem EastReading.of_twin (fin : F.Final) (small : L≤80*g.base)
    (pair : TwinSuffix T K word word' right right' data data' t t') :
    EastReading F K word word' data data' t t' right right' := by
  refine ⟨?_,?_,small,pair,?_,?_⟩
  · rw [pair.left.text]
    exact (K.project_syntax T data word).shorter small
  · rw [pair.right.text]
    exact (K.project_syntax T data' word').shorter small
  · rw [fin]
    exact pair.left.available small F.space
  rw [fin,fin]
  exact pair.stop_final small F.space

def sender (F : Almanac T R s C L (Record D M V b Aux))
    (Z : D.E.Coarse B.k) (t : Incidence.Program A M V D b Aux g.d)
    (source h : Nat) :=
  (departing F t source h).LeftFields (B:=B) (R:=R) (s:=s) Z source (headAt t)

theorem WestReading.of_final (fin : F.Final) (first : WellFormed L t)
    (next : WellFormed L t') (same : Smooth R.letter t t' source)
    (now : Alive (F.line t) source) : WestReading F t t' source :=
  ⟨same,fun _ le => (fin.smooth first next same now).clock now.2 le⟩

theorem sender_actual
    (fin : F.Final) (high : HighOrigin P₀ word data (F.actual t ok)
      start left right finish source)
    (guard : start+2*g.base*g.d≤left)
    (far : source+seamMargin K≤K.coord word right)
    (ax : Axis F t miss source anchor) :
    (screen F t miss source anchor h).LeftFields (B:=B) (R:=R) (s:=s) Z source
      (K.coord word right) ↔
    sender F (B:=B) Z (K.westTape (word.take left) left T data) source h := by
  have dep := high.high.departure high.before high.after high.text
  obtain ⟨same,num⟩ := dep.clipped high.text guard far
  have sz := (K.west_syntax (word.take left) left T data).shorter high.fit
  have read := WestReading.of_final fin ok sz same ⟨high.live,high.site⟩
  have pos : 0<K.coord word right := by
    have p := Nat.mul_pos (show 0<K.τ₀+400 by omega) K.small.1
    unfold seamMargin at far
    omega
  unfold sender
  rw [num]
  exact read.fields ax (ray_of_words B (dep.clipped_words high.text guard pos))

end
end GSH.Bidding
