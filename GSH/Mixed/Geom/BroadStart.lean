module

public import GSH.Mixed.Geom.BroadBase
public import GSH.Mixed.Geom.SmoothSeal

@[expose] public section

/-! Preservation of the physical base under a possibly unresolved
header. This also handles coincident administrative operations. -/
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


open Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {d b₀ : Nat} {Aux : Type}
  {D : GSH.Beacon.Ports U d}
  {H : Almanac T R s C L (Record D M V b₀ Aux)}
  {P Q Z W X : Incidence.Program A M V D b₀ Aux g.d}
  {a₀ c₀ : PortRef A M V D b₀ Aux g.d}


def Origin (L : Nat) (l : Geom.Tape A M Y g.d) :=
  l=[] ∨ ∃ u f, Closes L l u f

theorem Origin.claim (h : Origin L P) (Q : Incidence.Program A M V D b₀ Aux g.d) :
    headAt P=0 ∨ ∃ a : PortRef A M V D b₀ Aux g.d,
      a.Known L (P++Q) ∧ a.output=headAt P ∧ a.kind.hard := by
  rcases h with rfl|⟨u,f,h⟩
  · exact .inl rfl
  rw [h.ending]
  have act : ActiveFrame L (u++f.emit++Q) u f Q := ⟨rfl,Geom.Kind.active h.hard,h.valid⟩
  exact .inr ⟨⟨_,_,_⟩,Spot.here act,by simp [headAt],h.hard⟩

theorem Origin.keep (h : Origin L l) (ok : WellFormed L t)
    (early : headAt l<i) {letter : A}
    (smooth : Smooth letter (l++v) t i) : ∃ w, t=l++w ∧ WellFormed L w := by
  rcases h with rfl|⟨u,f,h⟩
  · exact ⟨t,rfl,ok⟩
  rw [h.ending] at smooth early ⊢
  have trim : headAt (u++f.interior)<i := by simpa [headAt] using early
  have eq : u++f.emit++v=u++f.interior++Symbol.output f.endTrim f.kind f.payload::v := by
    simp [Frame.emit,Frame.closing]
  obtain ⟨w,id⟩ := smooth.earlier eq (Geom.Kind.active h.hard) trim
  have e : t=u++f.emit++w := by simpa [Frame.emit,Frame.closing] using id
  obtain ⟨p⟩ := (finish_here e).display ok
  exact ⟨w,e,p.suffix_ok⟩

namespace Base

theorem chapter (old : WellFormed L P) (new : WellFormed L Q)
    (start : Origin L P) (early : headAt P≤i)
    (later : i≤headAt P+headAt (cutSeal Q).1) : Base L P Q i :=
  of_step old new early later (start.claim _)

theorem change (base : Base L P Q i) (broad : Broad H (P++Q) i j)
    (start : Origin L P) (valid : WellFormed L W)
    (smooth : Smooth R.letter (P++Q) W i) :
    ∃ Q', W=P++Q' ∧ Base L P Q' i := by
  have := base.west broad
  have := reachPositive g
  obtain ⟨Q',rfl,ok⟩ := start.keep valid (by omega) smooth
  exact ⟨Q',rfl,base.left,ok,base.early,start.claim _,
    fun _ h lo hi => base.clear (h.from_smooth smooth.symm hi) lo hi⟩

theorem shift (base : Base L P Q i) (broad : Broad H (P++Q) i j)
    (smooth : Smooth R.letter (P++Q) (P++W) i)
    (place : i+headAt Z=i'+headAt P) :
    Smooth R.letter (Z++(cutSeal Q).1) (Z++(cutSeal W).1) i' := by
  have := base.through broad
  have := base.early
  have := broad.order
  have eq := smooth.strip.episode (by omega)
  rw [show i'=headAt Z+(i-headAt P) by omega]
  exact eq.prepend _

end Base
end
end GSH.Relocation

