import GSH.PositiveForm.Occurrences

/-!
A test of the shared dictionary claim via two residuals of one finitely
generated submonoid. The larger alphabet occurs only in this corollary.
All statements here use the original alphabet before a marker is added.
-/
set_option autoImplicit false
namespace Quotients
open GSH GSH.PositiveForm

variable {A : Type}
abbrev Marked (A : Type) := A ⊕ Option Bool
def letters (w : List A) : List (Marked A) := w.map Sum.inl
def start : Marked A := .inr none
def stop (b : Bool) : Marked A := .inr (some b)
def tail (b : Bool) (w : List A) := letters w ++ [stop b]
def marked (b : Bool) (w : List A) := start :: tail b w

private theorem strip {u w : List A} {t : List (Marked A)} {b : Bool}
    (h : letters u ++ t = tail b w) : ∃ v, w = u ++ v ∧ t = tail b v := by
  induction u generalizing w with
  | nil => exact ⟨w,rfl,h⟩
  | cons a u ih =>
    cases w with
    | nil => simp [letters,tail,stop] at h
    | cons c w =>
      have e : a=c ∧ letters u ++ t = tail b w := by simpa [letters,tail] using h
      obtain ⟨v,rfl,rfl⟩ := ih e.2
      exact ⟨v,by rw [e.1]; rfl,rfl⟩

private theorem ends {u w : List A} {t : List (Marked A)} {j b : Bool}
    (h : tail j u ++ t = tail b w) : w=u ∧ j=b := by
  unfold tail at h
  rw [List.append_assoc] at h
  obtain ⟨v,e,k⟩ := strip h
  cases v with
  | nil =>
    simp [letters,tail,stop] at k
    exact ⟨by simpa using e,k.1⟩
  | cons => simp [letters,tail,stop] at k

variable (D P : List (List A)) (E B : Bool → List (List A))

def generators : List (List (Marked A)) :=
  D.map letters ++ P.map (fun p => start :: letters p) ++
    [false,true].flatMap (fun b => (B b).map (tail b) ++ (E b).map (marked b))

private theorem member (v : List (Marked A)) :
    v ∈ generators D P E B ↔
      ((∃ d ∈ D, letters d = v) ∨ (∃ p ∈ P, start :: letters p = v)) ∨
      ∃ b, (∃ q ∈ B b, tail b q = v) ∨ (∃ e ∈ E b, marked b e = v) := by
  have covers (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  simp only [generators,List.mem_append,List.mem_map,List.mem_flatMap,covers,true_and]

private theorem finish {z : List (Marked A)} (h : Iter (fun v => v ∈ generators D P E B) z)
    (w : List A) (b : Bool) (eq : z = tail b w) :
    join (Iter (fun v => v ∈ D)) (fun q => q ∈ B b) w := by
  induction h generalizing w with
  | nil => simp [tail] at eq
  | @cons p u hp _ ih =>
    rcases (member D P E B _).mp hp with ((⟨d,hd,rfl⟩|⟨r,_,rfl⟩)|⟨j,⟨q,hq,rfl⟩|⟨e,_,rfl⟩⟩)
    · obtain ⟨v,rfl,hv⟩ := strip eq
      obtain ⟨m,x,hm,hx,rfl⟩ := ih v hv
      exact ⟨d++m,x,.cons hd hm,hx,(List.append_assoc ..).symm⟩
    · cases w <;> simp [tail,letters,start,stop] at eq
    · obtain ⟨rfl,rfl⟩ := ends eq
      exact ⟨[],_,.nil,hq,rfl⟩
    · cases w <;> simp [tail,letters,start,stop,marked] at eq

private theorem first {z : List (Marked A)} (h : Iter (fun v => v ∈ generators D P E B) z)
    (w : List A) (b : Bool) (eq : z = marked b w) : side D ⟨E b,P,B b⟩ w := by
  induction h with
  | nil => contradiction
  | @cons p u hp rest ih =>
    rcases (member D P E B _).mp hp with ((⟨d,_,rfl⟩|⟨r,hr,rfl⟩)|⟨j,⟨q,_,rfl⟩|⟨e,he,rfl⟩⟩)
    · cases d with
      | nil => exact ih eq
      | cons => simp [marked,letters,start] at eq
    · obtain ⟨v,rfl,hv⟩ := strip (show letters r ++ u = tail b w from (List.cons.inj eq).2)
      exact .inr ⟨r,v,hr,finish D P E B rest v b hv,rfl⟩
    · cases q <;> simp [marked,letters,start,tail,stop] at eq
    · obtain ⟨rfl,rfl⟩ := ends (show tail j e ++ u = tail b w from (List.cons.inj eq).2)
      exact .inl he

theorem decode (w : List A) (b : Bool) :
    Iter (fun v => v ∈ generators D P E B) (marked b w) ↔ side D ⟨E b,P,B b⟩ w := by
  refine ⟨fun h => first D P E B h w b rfl,?_⟩
  have one (v : List (Marked A)) (m : v ∈ generators D P E B) :
      Iter (fun z => z ∈ generators D P E B) v := by
    simpa using (Iter.cons m (Iter.nil (L:=fun z => z ∈ generators D P E B)))
  rintro (he|⟨p,_,hp,⟨d,q,hd,hq,rfl⟩,rfl⟩)
  · exact one _ ((member D P E B _).mpr (.inr ⟨b,.inr ⟨w,he,rfl⟩⟩))
  · have front := one _ ((member D P E B _).mpr (.inl (.inr ⟨p,hp,rfl⟩)))
    have back := one _ ((member D P E B _).mpr (.inr ⟨b,.inl ⟨q,hq,rfl⟩⟩))
    have mid : Iter (fun v => v ∈ generators D P E B) (letters d) := by
      induction hd with
      | nil => exact .nil
      | @cons v t hv _ ih =>
        simpa [letters] using ((one _ ((member D P E B _).mpr (.inl (.inl ⟨v,hv,rfl⟩)))).append ih)
    simpa [marked,letters,tail] using front.append (mid.append back)

theorem two_residuals (ha : Listed A) (L : Lang A) (reg : Regular L) :
    ∃ G : List (List (Marked A)), ∀ w, L w ↔
      Iter (fun v => v ∈ G) (marked false w) ∧ Iter (fun v => v ∈ G) (marked true w) := by
  obtain ⟨D,P,E,B,k⟩ := single_intersection ha L reg
  refine ⟨generators D P E B,fun w => ?_⟩
  rw [decode,decode]
  exact (k w).2

/-- Only stars of finite languages, one-letter residuals, restrictions
along letter injections and binary intersections are needed. Every
alphabet introduced by a rule is finite. -/
inductive Generated : {A : Type} → Lang A → Prop where
  | dict {A : Type} (ha : Listed A) (D : List (Word A)) :
      Generated (Iter (fun v => v ∈ D))
  | left {A : Type} (a : A) {L : Lang A} :
      Generated L → Generated (fun w => L (a :: w))
  | right {A : Type} (a : A) {L : Lang A} :
      Generated L → Generated (fun w => L (w ++ [a]))
  | restrict {A B : Type} (ha : Listed A) (f : A → B)
      (inj : ∀ x y, f x = f y → x = y) {L : Lang B} :
      Generated L → Generated (fun w => L (w.map f))
  | inter {A : Type} {L K : Lang A} :
      Generated L → Generated K → Generated (fun w => L w ∧ K w)

theorem marked_listed (ha : Listed A) : Listed (Marked A) := by
  obtain ⟨xs,h⟩ := ha
  refine ⟨(xs.map Sum.inl) ++ [start,stop false,stop true], ?_⟩
  intro x
  cases x with
  | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,h _,rfl⟩)
  | inr j =>
    cases j with
    | none => exact List.mem_append_right _ List.mem_cons_self
    | some b => cases b <;> simp [stop]

theorem from_two (ha : Listed A) (G : List (Word (Marked A))) (L : Lang A)
    (eq : ∀ w, L w ↔ Iter (fun v => v ∈ G) (marked false w) ∧
      Iter (fun v => v ∈ G) (marked true w)) : Generated L := by
  have h (b : Bool) : Generated (fun w => Iter (fun v => v ∈ G) (marked b w)) := by
    have gen := Generated.dict (marked_listed ha) G
    exact Generated.restrict ha Sum.inl (fun _ _ e => Sum.inl.inj e)
      (.right (stop b) (.left start gen))
  rw [GSH.ext eq]
  exact .inter (h false) (h true)

private theorem regular_both {L R : Lang A} (h : Regular L) (g : Regular R) :
    Regular (fun w => L w ∧ R w) := by
  obtain ⟨Q,C,hq,rfl⟩ := h
  obtain ⟨S,N,hs,rfl⟩ := g
  let step := fun (s : Q × S) (a : A) => (C.update s.1 a, N.update s.2 a)
  let M : Machine A (Q × S) :=
    ⟨step,(C.start,N.start),fun s => C.accepts s.1 ∧ N.accepts s.2⟩
  have run (w : Word A) (q : Q) (r : S) :
      w.foldl step (q,r) = (w.foldl C.update q, w.foldl N.update r) := by
    induction w generalizing q r with
    | nil => rfl
    | cons a w ih => exact ih _ _
  refine ⟨_,M,hq.prod hs,GSH.ext fun w => ?_⟩
  simp only [Machine.lang,Machine.run,M,run]

theorem Generated.regular {L : Lang A} (g : Generated L) : Regular L := by
  induction g with
  | @dict X _ D =>
    have e : (fun w : Word X => w ∈ D) = (fun w => ∃ u ∈ D, w = u) := by
      apply GSH.ext
      simp
    rw [e]
    exact regular_of_bound (AtMost.unionList D _ AtMost.singleton).star
  | left a _ ih =>
    obtain ⟨Q,C,hq,rfl⟩ := ih
    exact ⟨Q,{C with start := C.update C.start a},hq,rfl⟩
  | right a _ ih =>
    obtain ⟨Q,C,hq,rfl⟩ := ih
    refine ⟨Q,{C with accepts := fun q => C.accepts (C.update q a)},hq,GSH.ext fun w => ?_⟩
    simp [Machine.lang,Machine.run,List.foldl_append]
  | restrict _ f _ _ ih =>
    obtain ⟨Q,C,hq,rfl⟩ := ih
    refine ⟨Q,⟨fun q a => C.update q (f a), C.start, C.accepts⟩,hq,GSH.ext fun w => ?_⟩
    simp [Machine.lang,Machine.run,List.foldl_map]
  | inter _ _ ih jh => exact regular_both ih jh

theorem generated_iff (ha : Listed A) (L : Lang A) :
    Generated L ↔ Regular L := by
  refine ⟨Generated.regular,fun h => ?_⟩
  obtain ⟨G,eq⟩ := two_residuals ha L h
  exact from_two ha G L eq

theorem regular_iff_two (ha : Listed A) (L : Lang A) :
    Regular L ↔ ∃ G : List (Word (Marked A)), ∀ w, L w ↔
      Iter (fun v => v ∈ G) (marked false w) ∧ Iter (fun v => v ∈ G) (marked true w) :=
  ⟨two_residuals ha L,fun ⟨G,eq⟩ => (from_two ha G L eq).regular⟩

#print Generated
#check two_residuals
#check regular_iff_two
#check generated_iff
#print axioms two_residuals
#print axioms regular_iff_two
#print axioms Generated.regular
#print axioms generated_iff

end Quotients
