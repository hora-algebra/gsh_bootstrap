module

public import GSH.Mixed.Geom.SignedPorts
public import GSH.Mixed.Geom.TrialMirror

@[expose] public section

/-! A frame strictly beyond the first visible output has its
entire input code and input displacement visible, even if
there are intervening ordered gaps and erased supports. -/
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


def Continues (L : Nat) (t t' : Incidence.Program A M V D b Aux d)
    (x : Int) (o : Nat) :=
  ∀ c c' : PortRef A M V D b Aux d, c.Known L t → c'.Known L t' → Moved x c c' →
    o<c.output → c'.data=c.data ∧ (c'.input:Int)=c.input+x

theorem continues
    {u v₁ z : Incidence.Program A M V D b Aux g.d} {f : Frame A M (Record D M V b Aux) g.d}
    (pos : 0<L) (here : ActiveFrame L t u f v₁) (there : t'=z++v₁)
    (offset : (headAt z:Int)=endAt u f+x) :
    Continues L t t' x (endAt u f) := by
  intro c c' h h' same lt
  obtain ⟨m,l,r,k,lo,hi,eq⟩ := h
  have before : u.length<m.length := by
    rcases Nat.lt_trichotomy u.length m.length with e|e|e
    · exact e
    · obtain ⟨rfl,rfl,_⟩ := here.same k e
      omega
    have := k.before here e
    have := here.length
    omega
  obtain ⟨l₀,x₀,v₀⟩ := here.later k before
  have read : ActiveFrame L t' (z++l₀) l r :=
    ⟨by rw [there,v₀];simp [List.append_assoc],k.active,k.valid⟩
  let w : PortRef A M V D b Aux g.d :=
    ⟨Basis.erase l,headAt (z++l₀),endAt (z++l₀) l⟩
  have trueW : w.Known L t' := Spot.here read
  have entry : (w.input:Int)=c.input+x := by
    change (headAt (z++l₀):Int)=_
    have e : headAt f.emit=f.writing.length := by simp [headAt]
    rw [x₀,head_advance,head_advance,e] at lo
    rw [head_advance]
    unfold endAt at offset
    omega
  have sameW : w=c' := by
    apply trueW.same h' pos
    have := same.output
    change ((headAt (z++l₀)):Int)=_ at entry
    change endAt (z++l₀) l=c'.output
    unfold endAt at *
    omega
  rw [←sameW]
  exact ⟨eq,entry⟩

structure SeenAs (L : Nat) (t t' : Incidence.Program A M V D b Aux d) (x : Int)
    (a a' : PortRef A M V D b Aux d) : Prop where
  seen : a.Known L t
  seen' : a'.Known L t'
  moved : Moved x a a'
  after : Continues L t t' x a.output

theorem observedAs (size : L≤80*g.base) (pos : 0<L) (pair : TwinPanel u₀ u₁ right right')
    (live : u₀.frame.kind≠.passive) :
    SeenAs L t t' ((K.coord word' right':Int)-K.coord word right) u₀.ref u₁.ref := by
  have live' : u₁.frame.kind≠.passive := by rw [←pair.bits];exact live
  have stop := pair.stop
  refine ⟨Panel.known size live,Panel.known size live',⟨pair.bits.symm,pair.data.symm,?_,?_,?_⟩,?_⟩
  · rw [u₀.ref_positions.2,u₁.ref_positions.2]
    omega
  · rw [u₀.ref_left,u₁.ref_left]
    have := pair.left
    omega
  · rw [u₀.ref_right,u₁.ref_right]
    have := pair.right
    omega
  have real : ActiveFrame L t u₀.left u₀.frame u₀.rest :=
    ⟨u₀.text,live,u₀.ready.shorter size⟩
  apply continues pos real (z:=u₁.left++u₁.frame.emit)
  · rw [pair.rest]
    exact u₁.text
  rw [u₁.prefix_size]
  change (u₁.stop:Int)=u₀.stop+_
  omega

end
end GSH.Bidding
