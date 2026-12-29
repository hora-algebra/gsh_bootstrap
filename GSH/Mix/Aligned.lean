module

public import GSH.Mix.Runs
public import GSH.Mix.Microscopic

@[expose] public section

/-!
The marked phase choices of §11.2. In the large-period case both
rejections at the alignment and the ordinary-right rejection at each
allowed phase only need the neighboring full copy.
-/

set_option autoImplicit false
namespace GSH.Mix.Aligned
open GSH.Mix.Period GSH.Mix.Residues GSH.Mix.Runs GSH.Mix.Microscopic

variable {P Q : Int → Prop} {x y s B q k z b m : Int}

theorem next_unique {t u : Int} (a : Next P x t) (c : Next P x u) : t=u :=
  Int.le_antisymm (a.2.2 _ c.1 c.2.1) (c.2.2 _ a.1 a.2.1)

theorem next_stable {t : Int} (near : Next P x t) (l : x≤y) (h : y≤t) :
    Next P y t :=
  ⟨near.1,h,fun _ a g => near.2.2 _ a (by omega)⟩

theorem next_exists (recurs : ∀ t, ∃ y, t≤y ∧ P y) (x : Int) : ∃ t, Next P x t := by
  obtain ⟨t,lo,pt,first⟩ := earliest (recurs x)
  exact ⟨t,pt,lo,fun y hy ge =>
    Classical.byContradiction (fun small => first y ge (by omega) hy)⟩

theorem steady (spos : 0<s) (gap : 2*s≤B) (space : Spaced P B)
    (avail : ∀ i, x≤i → i<x+2*s → ∃ t, Next P i t) :
    ∃ a t, x≤a ∧ a+s≤x+2*s ∧ ∀ i, a≤i → i<a+s → Next P i t := by
  obtain ⟨t,h⟩ := avail x (by omega) (by omega)
  by_cases far : x+s≤t
  · exact ⟨x,t,by omega,by omega,fun _ l u => next_stable h l (by omega)⟩
  obtain ⟨v,g⟩ := avail (x+s) (by omega) (by omega)
  have lo := h.2.1
  have hi := g.2.1
  have stretch := space _ _ h.1 g.1 (by omega)
  exact ⟨x+s,v,by omega,by omega,fun _ l u => next_stable g l (by omega)⟩

theorem behind (past : Spaced P B) (h : P z) (lo : z≤x) (hi : x<z+B) :
    Last P x z := by
  refine ⟨h,lo,?_⟩
  intro t ht bound
  by_cases lt : z<t
  · have := past _ _ h ht lt
    omega
  omega

theorem align (pb : 0<b) (gap : 12*b<B) (future : Spaced Q B)
    (avail : ∀ i, z≤i → i≤z+12*b → ∃ t, Next Q i t) :
    ∃ c t, z≤c ∧ c≤z+3*b ∧ Next Q c t ∧ (t-c)%b=0 := by
  obtain ⟨a,t,lo,hi,stable⟩ := steady (x:=z) pb (by omega) future
    (fun i l r => avail i l (by omega))
  obtain ⟨c,l,u,eq⟩ := in_band pb a t
  have diff := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm
  exact ⟨c,t,by omega,by omega,stable c l u,diff⟩

theorem permitted (pm : 0<m) (pb : m<b) (gap : 12*b<B)
    (past : Spaced P B) (future : Spaced Q B) (mark : P z)
    (avail : ∀ i, z≤i → i≤z+12*b → ∃ t, Next Q i t) :
    ∃ a t, z+4*b≤a ∧ a+m≤z+12*b ∧
      ∀ c, a≤c → c<a+m →
        Last P c z ∧ Next Q c t ∧ (t-c)%b=m-(c-a) ∧ 0<(t-c)%b ∧ (t-c)%b≤m := by
  obtain ⟨j,t,lo,hi,stable⟩ := steady (s:=2*b) (x:=z+4*b)
    (by omega) (by omega) future (fun i l r => avail _ (by omega) (by omega))
  obtain ⟨a,l,u,eq⟩ := in_band (show 0<b by omega) j (t-m)
  refine ⟨a,t,by omega,by omega,?_⟩
  intro c lc hc
  have h : (t-c)%b=m-(c-a) := by
    have goal : t-c=(t-a)-(c-a) := by omega
    have m0 : (t-a)%b=m%b := by
      rw [show t=(t-m)+m by omega]
      obtain ⟨v,e⟩ := difference eq
      rw [show t-m+m-a=m+(-v)*b by rw [Int.neg_mul]; omega,
          Int.add_mul_emod_self_right]
    rw [goal,congr_sub m0 rfl,Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨behind past mark (by omega) (by omega),stable _ (by omega) (by omega),
    h,by omega,by omega⟩


structure Choice (P Q : Int → Prop) (z q k b m a c t h : Int) : Prop where
  aligned : z≤c ∧ c≤z+3*b
  past_visible : c-q≤z-k ∧ P z
  future : Next Q c t
  future_visible : t+k≤c+q
  forbidden : (t-c)%b=0
  window : z+4*b≤a ∧ a+m≤z+12*b
  permitted : ∀ x, a≤x → x<a+m →
    0<x-c ∧ x-c≤12*b ∧ Last P x z ∧
    (∀ u, P u → ¬(x-3*b≤u ∧ u≤x)) ∧
    Next Q x h ∧ h+k≤x+q ∧ 0<(h-x)%b ∧ (h-x)%b≤m

theorem select (pm : 0<m) (pb : m<b) (gap : 12*b<B)
    (look : k+12*b≤q)
    (past : Spaced P B) (future : Spaced Q B) (mark : P z)
    (reflected : Q (z+q-k)) :
    ∃ a c t h, Choice P Q z q k b m a c t h := by
  have avail : ∀ i, z≤i → i≤z+12*b → ∃ t, Next Q i t := by
    intro i _ bound
    obtain ⟨t,lo,qt,first⟩ := earliest
      (show ∃ t, i≤t ∧ Q t from ⟨z+q-k,by omega,reflected⟩)
    exact ⟨t,qt,lo,fun y hy ge =>
      Classical.byContradiction (fun small => first y ge (by omega) hy)⟩
  obtain ⟨c,t,lc,hc,atC,zero⟩ := align (by omega : 0<b) gap future avail
  obtain ⟨a,h,la,ha,atA⟩ := permitted pm pb gap past future mark avail
  have t_bound := atC.2.2 _ reflected (by omega)
  refine ⟨a,c,t,h,⟨lc,hc⟩,⟨by omega,mark⟩,atC,by omega,zero,⟨la,ha⟩,?_⟩
  intro x lo hi
  obtain ⟨hx,hf,_,s,u⟩ := atA x lo hi
  have h_bound := hf.2.2 _ reflected (by omega)
  refine ⟨by omega,by omega,hx,?_,hf,by omega,s,u⟩
  intro v pv hh
  have := hx.2.2 v pv hh.2
  omega

variable {A : Type} {f : Int → A} {r : Int}

/-- Selection at a large period, including both required
aperiodicity margins for the subsequent terminal test. -/
theorem large (pm : 0<m) (pb : m<b) (gap : 12*b<B)
    (look : k+12*b≤q) (high : Least q f) (threshold : B≤r) (big : r<q)
    (past : Spaced P B) (period : Periodic q P)
    (forward : ∀ t, Q t ↔ P (t+k))
    (cover : ∀ t, ¬Low (B-1) (t-20*B) t f →
      ∃ z, P z ∧ t+37*B≤z ∧ z≤t+43*B) :
    ∃ z a c t h, Choice P Q z q k b m a c t h ∧
      ¬Low r (c-400*r) c f ∧
      ∀ x, a≤x → x<a+m → ¬Low r (x-400*r) x f := by
  obtain ⟨z,mark,bad⟩ := marker high big (by omega : 2≤B) threshold P cover
  have future : Spaced Q B := by
    intro x y hx hy lt
    have := past _ _ ((forward _).mp hx) ((forward _).mp hy) (by omega)
    omega
  have upper : Q (z+q-k) := by
    rw [forward,Int.sub_add_cancel,period]
    exact mark
  obtain ⟨a,c,t,h,done⟩ := select pm pb gap look past future mark upper
  have u := done.aligned
  have v := done.window
  refine ⟨z,a,c,t,h,done,extend_bad (by omega) bad (by omega) (by omega),?_⟩
  exact fun _ lo hi => extend_bad (by omega) bad (by omega) (by omega)

end GSH.Mix.Aligned
