module

public import GSH.Pilot.Active

@[expose] public section

/-!
After the coarse guard has been frozen, choose a single fine
remainder for the entire ordinary late family. The virtual test
can then cost only a fixed number of copies. Both assertions are
independent of the actual displacement of a chosen copy.
-/
set_option autoImplicit false
namespace GSH.Pilot
open Orbit Pinning Pinning.Assembly Physical Stages High
open Mix.Residues
variable {A E : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {L : Lamp A} {a : Factors L}
    {u : Orbit.Demand a} {f g : Line A}
    {z x y d q p t₀ m₀ : Int} {j : P.J} {b : P.B}

variable {v α l r : Int} {U V : Int → Prop} {i : Fin P.copies}
    {s : Family n} {D : B.Draft z (.ordinary s) j b v} {R : Request D}

theorem pilot (h : Tune P a) (S : Stretch L f g q d l r) (u : Orbit.Demand a)
    (short : q≤u.before ∧ q≤u.after) (p : Int) (D : B.Draft z (.ordinary s) j b v) :
    ∃ α, Digit P.D α ∧ Token u f g q d l r (p+P.D*D.value) α := by
  obtain ⟨α,e,b,v⟩ := S.late u (p+P.D*D.value) h.token short h.room
  exact ⟨α,⟨e,b⟩,v⟩

structure Collar (B : Assembly P A k) (L : Lamp A) (s : Family n) (p o q l r d : Int) :
    Prop where
  small : q<(B.F.lev (s.h.val+1)).d
  later : s.late=true
  left : ∀ x, Band B.F.toFrame s o x → l≤p+x-q-L.k-3*L.b
  right : ∀ x, Band B.F.toFrame s o x → p+x+q+L.k≤r
  close : ∀ x y, Band B.F.toFrame s o x → Band B.F.toFrame s o y → x≤y+2*d

theorem enough (h : Tune P a)
    (token : Token u f g q d l r (p+P.D*D.value) α)
    (pq : 0<q) (collar : Collar B L s p (α+P.D*D.value) q l r d)
    {t : B.F.Tag} (offer : R.Issued i t x y)
    (off : B.F.offset t=α+P.D*D.value) : u.Late d f (p+x) := by
  have b := (B.F.left offer.1.2.2.1).2.2 s (congrArg Prod.fst offer.1.1)
  rw [off] at b
  have phase := offer.late rfl collar.later pq collar.small
  rw [off] at phase
  have set := congr_add (show p%(q*P.σ)=p%(q*P.σ) from rfl) phase
  rw [show p+(α+P.D*D.value)=p+P.D*D.value+α by omega] at set
  exact token.use _ (down set (Int.dvd_mul_right ..))
    (down set (Int.dvd_trans h.later (Int.dvd_mul_left ..))) (collar.left _ b) (collar.right _ b)

theorem late (h : Tune P a)
    (token : Token u f g q d l r (p+P.D*D.value) α)
    (pq : 0<q) (pd : 0<d) (collar : Collar B L s p (α+P.D*D.value) q l r d)
    {prot : Protection B U V} (use : R.Uses prot) (a₀ : Digit P.D α) :
    ∃ bad : Fin P.copies → Prop, Mix.Small bad (L.k+3*L.b+1).toNat ∧
      ∀ i, ¬bad i → ∃ t x y, R.Issued i t x y ∧
      (∀ w, U w → ¬B.marked w t.1) ∧ B.Aphase t.1=α ∧
      B.F.offset t=α+P.D*D.value ∧ u.Passes d L.m f (p+x) := by
  let selected (c : Int) (i : Fin P.copies) :=
    ∃ t y, R.Issued i t (c-p) y ∧ B.F.offset t=α+P.D*D.value
  let E (c : Int) := ∃ i, selected c i
  have legal (c : Int) (e : E c) : Band B.F.toFrame s (α+P.D*D.value) (c-p) := by
    obtain ⟨i,t,y,g,r⟩ := e
    rw [←r]
    exact (B.F.left g.1.2.2.1).2.2 s (congrArg Prod.fst g.1.1)
  have near (x y : Int) (e : E x) (g : E y) : x≤y+2*d := by
    have := collar.close _ _ (legal _ e) (legal _ g)
    omega
  have pass (c : Int) (e : E c) : u.Late d f c := by
    obtain ⟨i,t,y,g,e⟩ := e
    have w := enough h token pq collar g e
    rwa [show p+(c-p)=c by omega] at w
  have limited := Orbit.Demand.Late.loss pd near pass
  have one (c : Int) : Mix.Small (selected c) 1 := by
    apply Mix.Small.unique
    rintro i j ⟨t,y,g,_⟩ ⟨t',y',g',_⟩
    exact g.injective g' rfl
  have lost := limited.bind (r:=selected) (fun c _ => one c)
  rw [Nat.mul_one] at lost
  refine ⟨_,lost,?_⟩
  intro i clear
  obtain ⟨t,x,y,g,ok,b,off⟩ := use.passive a₀ i
  have f₀ := off s rfl collar.later
  refine ⟨t,x,y,g,ok,b,f₀,(enough h token pq collar g f₀).passes ?_⟩
  intro bad
  have yes : selected (p+x) i := ⟨t,y,by rw [show p+x-p=x by omega];exact g,f₀⟩
  exact clear ⟨_,⟨⟨i,yes⟩,bad⟩,yes⟩

end GSH.Pilot
