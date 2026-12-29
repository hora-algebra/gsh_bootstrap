module

public import GSH.Mix.Bands

@[expose] public section

/-!
The one-sided marker distances of §§7.8 and 11.3. Marker positions
themselves, on the unrolled integer line, are supplied as predicates.
-/

set_option autoImplicit false
namespace GSH.Mix.Microscopic
open GSH.Mix.Bands GSH.Mix.Residues

def Spaced (P : Int → Prop) (b : Int) :=
  ∀ x y, P x → P y → x<y → x+b≤y

def Last (P : Int → Prop) (x t : Int) :=
  P t ∧ t≤x ∧ ∀ a, P a → a≤x → a≤t

def Next (P : Int → Prop) (x t : Int) :=
  P t ∧ x≤t ∧ ∀ a, P a → x≤a → t≤a

variable {P Q : Int → Prop} {x y t u m b : Int}

theorem last_change (h : Last P x t) (g : Last P y u) (lt : x<y)
    (neq : t≠u) : x<u ∧ u≤y := by
  have a := g.2.2 _ h.1 (by have := h.2.1; omega)
  by_cases old : u≤x
  · have c := h.2.2 _ g.1 old
    omega
  exact ⟨by omega,g.2.1⟩

theorem next_change (h : Next P x t) (g : Next P y u) (lt : x<y)
    (neq : t≠u) : x<t+1 ∧ t+1≤y := by
  have a := h.2.2 _ g.1 (by have := g.2.1; omega)
  by_cases ahead : y≤t
  · have c := g.2.2 _ h.1 ahead
    omega
  have := h.2.1
  omega

/-- If a coarse target is ever tested, the appropriate next marker
is identical at all positions at which that target is tested. -/
theorem future_far (h : Next P x t) (g : Next P y u)
    (narrow : x<y+b ∧ y<x+b) (test : x+b≤t) (test' : y+b≤u) :
    t=u := by
  have a := h.2.2 _ g.1 (by omega)
  have c := g.2.2 _ h.1 (by omega)
  omega

theorem past_far (h : Last P x t) (g : Last P y u)
    (narrow : x<y+b ∧ y<x+b) (test : t+b≤x) (test' : u+b≤y) :
    t=u := by
  have a := h.2.2 _ g.1 (by omega)
  have c := g.2.2 _ h.1 (by omega)
  omega

theorem common_reference {E : Int → Prop} {f : Int → Int}
    (same : ∀ x y, E x → E y → f x=f y) :
    ∃ t, ∀ x, E x → f x=t := by
  by_cases ex : ∃ x, E x
  · obtain ⟨x,hx⟩ := ex
    exact ⟨f x,fun y hy => same y x hy hx⟩
  · exact ⟨0,fun x h => False.elim (ex ⟨x,h⟩)⟩

structure Sweep (p : Trial m b) where
  spacing : Int
  past : Int → Prop
  future : Int → Prop
  extra : Int → Prop
  V : Int → Int
  T : Int → Int
  left : ∀ x, p.candidate x → Last past x (V x)
  right : ∀ x, p.candidate x → Next future x (T x)
  gapPast : Spaced past spacing
  gapFuture : Spaced future spacing
  gapExtra : Spaced extra spacing
  narrow : ∀ x y, p.candidate x → p.candidate y → x+3*b+2<y+spacing

namespace Sweep
variable {p : Trial m b} (s : Sweep p)

def ref (x : Int) := (s.V x,s.T x)
def zone (p : Trial m b) (P : Int → Prop) (t : Int) :=
  P t ∧ ∃ x, p.candidate x ∧ t≤x ∧ x≤t+3*b
def crossed (p : Trial m b) (t : Int) :=
   ∃ x y, p.candidate x ∧ p.candidate y ∧ x<t ∧ t≤y
def starts (t : Int) := zone p s.past t ∨ zone p s.extra t
def cuts (t : Int) := (s.past t ∧ crossed p t) ∨ (s.future (t-1) ∧ crossed p t)

theorem unique_zone (space : Spaced P s.spacing) : Small (zone p P) 1 := by
  apply Small.unique
  rintro t u ⟨pt,x,hx,a,c⟩ ⟨pu,y,hy,d,e⟩
  by_cases h : t<u
  · have := space _ _ pt pu h
    have := s.narrow y x hy hx
    omega
  by_cases h : u<t
  · have := space _ _ pu pt h
    have := s.narrow x y hx hy
    omega
  omega

theorem unique_cut (pb : 0<b) (space : Spaced P s.spacing) (a : Int) :
    Small (fun t => P (t-a) ∧ crossed p t) 1 := by
  apply Small.unique
  rintro t u ⟨pt,v,x,hv,hx,f,g⟩ ⟨pu,w,y,hw,hy,c,d⟩
  by_cases h : t<u
  · have := space _ _ pt pu (by omega)
    have := s.narrow y v hy hv
    omega
  by_cases h : u<t
  · have := space _ _ pu pt (by omega)
    have := s.narrow x w hx hw
    omega
  omega

theorem moves (x y : Int) (hx : p.candidate x) (hy : p.candidate y) (lt : x<y)
    (diff : s.ref x≠s.ref y) : ∃ t, s.cuts t ∧ x<t ∧ t≤y := by
  by_cases v : s.V x=s.V y
  · have t : s.T x≠s.T y := fun h => diff (by simp [ref,v,h])
    obtain ⟨f,g⟩ := next_change (s.right x hx) (s.right y hy) lt t
    refine ⟨s.T x+1,Or.inr ⟨?_,x,y,hx,hy,f,g⟩,f,g⟩
    simpa using (s.right x hx).1
  obtain ⟨f,g⟩ := last_change (s.left x hx) (s.left y hy) lt v
  exact ⟨s.V y,Or.inl ⟨(s.left y hy).1,x,y,hx,hy,f,g⟩,f,g⟩


/-- Both fine positions and full P-token offset intervals satisfy all
exact prescriptions, the stronger ordinary right restriction, and the
two left restrictions. For the P-token use with a later extrapolation
check, take the extra set empty here. -/
theorem select (pm : 0<m) (gap : m+1<b) (co : Coprime m b)
    (target : Int × Int → Int) :
    ∃ x, p.candidate x ∧ x%m=target (s.V x,s.T x)%m ∧
      m<(s.T x-x)%b ∧
      (∀ t, s.past t → ¬(t≤x ∧ x≤t+3*b)) ∧
      (∀ t, s.extra t → ¬(t≤x ∧ x≤t+3*b)) := by
  have pb : 0<b := by omega
  have moves : Small s.cuts 2 := by
    have low : Small (fun t => s.past t ∧ crossed p t) 1 := by
      simpa using s.unique_cut pb s.gapPast 0
    exact low.or (s.unique_cut pb s.gapFuture 1)
  have losses : Small s.starts 2 :=
    (s.unique_zone s.gapPast).or (s.unique_zone s.gapExtra)
  obtain ⟨x,here,phase,yes,avoid⟩ := p.choose pb co s.ref s.cuts s.starts
    moves losses s.moves target (fun a r => m<(a.2-r)%b)
    (fun a => allowed_right pm gap a.2)
  have skip : m<(s.T x-x)%b := by
    change m<(s.T x-x%b)%b at yes
    rwa [Int.sub_emod,Int.emod_emod,←Int.sub_emod] at yes
  exact ⟨x,here,phase,skip,
    fun t h e => avoid t (Or.inl ⟨h,x,here,e⟩) e,
    fun t h e => avoid t (Or.inr ⟨h,x,here,e⟩) e⟩

end Sweep

/-- A coarse residue imposed at the base survives the permitted fine
motion, with either orientation of the observation. -/
theorem future_coarse {t r c m k : Int} (exactly : (t-c)%m=r%m)
    (step : c≤x ∧ x≤c+k) : Carry.Close m (t-x) r k := by
  have h : Carry.Close m (t-x) (t-c) k := Carry.Close.near (by omega) (by omega)
  exact (h.trans (Carry.Close.of_eq_mod exactly)).mono (by omega)

theorem past_coarse {t r c m k : Int} (exactly : (c-t)%m=r%m)
    (step : c≤x ∧ x≤c+k) : Carry.Close m (x-t) r k := by
  have h : Carry.Close m (x-t) (c-t) k := Carry.Close.near (by omega) (by omega)
  exact (h.trans (Carry.Close.of_eq_mod exactly)).mono (by omega)

/-- Collapse the three exact kinds of position tests to a single
residue with the reference values as arguments. -/
theorem exacts {u v w : Int} (cop : Coprime u (v*w)) (pair : Coprime v w)
    (a r s : Int) :
    ∃ f : Int × Int → Int, ∀ x P T,
      x%(u*(v*w))=f (P,T)%(u*(v*w)) →
      x%u=a%u ∧ (T-x)%v=r%v ∧ (x-P)%w=s%w := by
  have ex : ∀ p : Int × Int, ∃ y, y%u=a%u ∧ y%v=(p.2-r)%v ∧ y%w=(s+p.1)%w := by
    intro p
    obtain ⟨q,h,z⟩ := pair.crt (p.2-r) (s+p.1)
    obtain ⟨y,e,g⟩ := cop.crt a q
    exact ⟨y,e,(down g (Int.dvd_mul_right v w)).trans h,
       (down g (Int.dvd_mul_left v w)).trans z⟩
  obtain ⟨f,ok⟩ := Classical.axiomOfChoice ex
  refine ⟨f,?_⟩
  intro x P T hit
  obtain ⟨a₀,r₀,s₀⟩ := ok (P,T)
  dsimp at r₀ s₀
  have g := down hit (Int.dvd_mul_left u (v*w))
  have h := (down g (Int.dvd_mul_right v w)).trans r₀
  have z := (down g (Int.dvd_mul_left v w)).trans s₀
  refine ⟨(down hit (Int.dvd_mul_right u (v*w))).trans a₀,?_,?_⟩
  · rw [show r=T-(T-r) by omega]
    exact congr_sub rfl h
  · rw [show s=s+P-P by omega]
    exact congr_sub z rfl

end GSH.Mix.Microscopic
