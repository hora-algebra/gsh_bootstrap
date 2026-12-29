module

public import GSH.Pilot.Late

@[expose] public section

/-!
The extra sweep can be fixed before trial data. Its first
coordinate is the nominal displacement and its second is the
real physical displacement, after any shift. A representative
only has to exist in the whole pure interval.
-/
set_option autoImplicit false
namespace GSH.Pilot
open Orbit Pinning Pinning.Assembly Physical Stages High PowerTrials
open Mix.Residues
variable {A E M V C H : Type} {T : Avoider.Action A M V}
    {K : Pulse.Kit T C} {P : Config E K.n K.τ}
    {B : Assembly P A K.k} {L : Lamp A} {a : Factors L}
    {u : Orbit.Demand a} {f g : Line A}
    {z x y d q p t₀ m v ℓ ρ η α κ : Int} {j : P.J} {b : P.B}
    {r : Role K.n} {D : B.Draft z r j b η}

structure Margins (B : Assembly P A K.k) (L : Lamp A) (q d p ℓ ρ x : Int) : Prop where
  large : (B.F.lev K.n).M+K.τ*q≤x
  warm : Pulse.Warm q K.τ (ℓ-p) (ρ-p) x
  words : x+30*B.F.N≤ρ-p
  left : ℓ≤p+x-L.k-12*L.b
  right : p+x+q+d+L.k≤ρ

structure Class (B : Assembly P A K.k) (a : Factors L)
    (q p v x : Int) : Prop where
  per : (p+x)%(q*K.τ)=v%(q*K.τ)
  hit : (p+x)%a.total=v%a.total

def motion (D : B.Draft z r j b η) (a : Factors L)
    (q d p ℓ ρ v α x y : Int) :=
  D.Region α x ∧ Class B a q p v y ∧ Margins B L q d p ℓ ρ y

theorem unshifted (h : Tune P a) (small : q≤L.Q) (pos : 0<q)
    {D : B.Draft z r j b ((v-p)/P.D)} (reg : D.Region ((v-p)%P.D) x) :
    Class B a q p v x := by
  have e := reg.intended
  have w := congr_add (show p%P.Φ=p%P.Φ from rfl) e
  rw [show p+(v-p)=v by omega] at w
  exact ⟨down w (P.phases q pos (h.cutoff.symm ▸ small)),down w h.phase⟩

theorem motion_domain (S : Stretch L f g q d ℓ ρ)
    (D : B.Draft z r j b η) (a : Factors L)
    (small : r=.inner → q≤P.Q₀)
    (rep : (p+x)%(q*K.τ)=v%(q*K.τ))
    (large : (B.F.lev K.n).M+K.τ*q≤x) (warm : Pulse.Warm q K.τ (ℓ-p) (ρ-p) x)
    (α : Int) :
    Domain D α (shift f p) (shift g p) (ℓ-p) (ρ-p) q x
      (motion D a q d p ℓ ρ v α) := by
  refine ⟨S.least.1,small,S.least.2.1.translate _,?_,large,warm,
    fun _ _ e => e.1,?_⟩
  · intro i lo hi
    exact S.pure (p+i) (by omega) (by omega)
  rintro w y ⟨_,hit,room⟩
  refine ⟨room.large,room.warm,?_,room.words⟩
  have step := congr_sub (rep.trans hit.per.symm) (show p%(q*K.τ)=p%(q*K.τ) from rfl)
  rwa [show p+x-p=x by omega,show p+y-p=y by omega] at step

theorem passes (sel : Slot u f g q d ℓ ρ K.τ v κ)
    (h : motion D a q d p ℓ ρ v α x y) :
    u.Passes d 0 f (p+y) ∧ (L.Q<q → L.allowed q g (p+y) κ) :=
  sel.use _ h.2.1.per h.2.1.hit h.2.2.left h.2.2.right

end GSH.Pilot
