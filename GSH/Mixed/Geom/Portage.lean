module

public import GSH.Mixed.Geom.SeamPrefix

@[expose] public section

/-! Transfer the west of a successful physical choice to
the spliced word. This proof works whether the east end is
a high receipt or a physical single V. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}
open GSH.Recall
variable {W : Cold.Almanac T R s C L D}
  {w' : Word α} {y' : Run α → Prior → D} {A' : Timeline T R s C L D}
  {k d e p₀ origin beginAt : Nat}


structure Portage (W : Cold.Almanac T R s C L D) (P : Pins K)
    (w w' : Word α) (y' : Run α → Prior → D) (t u : Tape α M D g.d) (i a d : Nat) :
    Prop where
  prefixRaw : Fragment R w w' 0 a
  text : u=K.project w' T y'
  new : WellFormed L u
  old : WellFormed L t
  dep : Departure P w' u T (a-Trial.reach g) a d
  coord : K.coord w a=d
  raw : LeftTest P w' a
  guard : a-Trial.reach g+2*g.base*g.d≤a
  strict : d+(a-Trial.reach g)<i+a
  far : i+seamMargin K≤d
  past : Smooth R.letter t u i
  visible : (W.line t).Exposed (W.line u) i
  site : (W.line u).site i
  live : i<W.stop u
  clear : Unmarked (observed T R t) i (d+1)
  slice : cut (fromGap R.letter t i) 0 ((K.coord w a:Int)-i)=
    cut (fromGap R.letter u i) 0 ((d:Int)-i)
  word : ∀ z : Int, 0≤z → z<d → line R.letter (letters t) z=line R.letter (letters u) z

variable {ok : WellFormed L t} {ok' : WellFormed L u}

theorem InLane.portage (lane : InLane (W.actual t ok) K w y beginAt origin i)
    (flight : Flight P w s origin a)
    (old : HighOrigin P w y (W.actual t ok) (a-Trial.reach g) a a (a+Trial.reach g) i)
    (hard : W.Final) (wf : WellFormed L u)
    (part : Fragment R w w' 0 a) (data : WestData K w a y y') (west : LeftTest P w' a)
    (text : u=K.project w' T y') (dep : Departure P w' u T (a-Trial.reach g) a d) :
    Portage W P w w' y' t u i a d := by
  have original := old.high.departure old.before old.after lane.text
  have guard := lane.guard flight
  obtain ⟨eq,kept,words⟩ := original.preserved dep lane.text text part data guard.1
  have prev := kept i guard.2.2
  have site := W.smooth_site ok wf prev lane.site
  have visible := hard.smooth ok wf prev ⟨lane.live,lane.site⟩
  have clear : Unmarked (observed T R t) i (K.coord w a+1) := lane.clear flight
  have strict := lane.distance flight eq
  refine ⟨part,text,wf,ok,dep,eq,west,guard.1,strict.2.1,strict.2.2,prev,visible,site,
    hard.available wf prev.lengths.2 site,by rwa [←eq],?_,?_⟩
  · exact original.westCut dep lane.text text part data guard.1 i
  rw [←eq]
  exact words

namespace Portage
variable (p₁ : Portage W P w w' y' t u i a d)
include p₁

theorem marks (clean : ∀ x, x≤d → d≤x+seamMargin K → (observed T R u x).2=none)
    (lo : i≤x) (hi : x≤d) :
    (observed T R t x).2=none ↔ (observed T R u x).2=none := by
  have first := p₁.clear x lo (by omega)
  have last : (observed T R u x).2=none := by
    by_cases near : d≤x+seamMargin K
    · exact clean x hi near
    exact p₁.dep.clear _ (by have := p₁.strict;omega) (by omega)
  rw [first,last]

theorem first (lo : i≤x) (hi : x+seamMargin K<d) :
    observed T R t x=observed T R u x := by
  refine Prod.ext ?_ ?_
  · change (signal T R.letter t _).1=(signal T R.letter u _).1
    rw [signal_label,signal_label,p₁.word _ (by omega) (by omega)]
  exact (p₁.clear x lo (by omega)).trans (p₁.dep.clear _ (by have := p₁.strict;omega) hi).symm

end Portage
end
end GSH.Mixed.Geom
