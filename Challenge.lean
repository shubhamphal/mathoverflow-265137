module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace Mathoverflow265137

open CategoryTheory Equiv

abbrev FreeGrp2 : Type := FreeGroup (Fin 2)

noncomputable abbrev FreeGrp2Hat : ProfiniteGrp.{0} :=
  ProfiniteGrp.profiniteCompletion.obj (GrpCat.of FreeGrp2)

noncomputable def freeGrp2Eta : FreeGrp2 →* FreeGrp2Hat :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of FreeGrp2)).hom

noncomputable def toProfiniteAut : Aut (GrpCat.of FreeGrp2) →* Aut FreeGrp2Hat :=
  ProfiniteGrp.profiniteCompletion.mapAut (GrpCat.of FreeGrp2)

instance instTopologicalSpaceAut (P : ProfiniteGrp.{0}) : TopologicalSpace (Aut P) :=
  ⨅ U : OpenNormalSubgroup P,
    TopologicalSpace.induced
      (fun φ : Aut P =>
        (fun x : P => QuotientGroup.mk' U.toSubgroup (φ.hom x),
         fun x : P => QuotientGroup.mk' U.toSubgroup (φ.inv x)))
      ⊥

noncomputable def nielsenSubgroup : Subgroup (Aut FreeGrp2Hat) :=
  Subgroup.closure (closure (Set.range toProfiniteAut))

noncomputable abbrev AutFreeGrp2Hat : ProfiniteGrp.{0} :=
  ProfiniteGrp.profiniteCompletion.obj (GrpCat.of (Aut (GrpCat.of FreeGrp2)))

noncomputable def autFreeGrp2Eta : Aut (GrpCat.of FreeGrp2) →* AutFreeGrp2Hat :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (Aut (GrpCat.of FreeGrp2)))).hom

noncomputable abbrev ZHat2 : ProfiniteGrp.{0} :=
  ProfiniteGrp.profiniteCompletion.obj (GrpCat.of (Multiplicative (ℤ × ℤ)))

noncomputable def abelHom : FreeGrp2Hat ⟶ ZHat2 :=
  ProfiniteGrp.profiniteCompletion.map
    (GrpCat.ofHom
      (FreeGroup.lift
        (Fin.cases (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
          (fun _ => Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))))))

noncomputable def iautSubgroup : Subgroup (Aut FreeGrp2Hat) where
  carrier := {φ : Aut FreeGrp2Hat | φ.hom ≫ abelHom = abelHom}
  one_mem' := Category.id_comp abelHom
  mul_mem' {φ ψ} hφ hψ :=
    (Category.assoc ψ.hom φ.hom abelHom).trans ((congrArg (ψ.hom ≫ ·) hφ).trans hψ)
  inv_mem' {φ} hφ :=
    (congrArg (φ.inv ≫ ·) hφ.symm).trans
      ((Category.assoc φ.inv φ.hom abelHom).symm.trans
        ((congrArg (· ≫ abelHom) φ.inv_hom_id).trans (Category.id_comp abelHom)))

noncomputable def nielsenIAutSubgroup : Subgroup (Aut FreeGrp2Hat) :=
  iautSubgroup ⊓ nielsenSubgroup

def innerAutHom (P : ProfiniteGrp.{0}) : P →* Aut P where
  toFun g :=
    { hom := ProfiniteGrp.ofHom
        { toFun := fun x => g * x * g⁻¹
          map_one' := (congrArg (· * g⁻¹) (mul_one g)).trans (mul_inv_cancel g)
          map_mul' := fun x y =>
            ((congrArg (· * g⁻¹) (mul_assoc g x y).symm).trans
              (congrArg (fun z => z * y * g⁻¹)
                (((mul_one (g * x)).symm.trans
                  (congrArg ((g * x) * ·) (inv_mul_cancel g).symm)).trans
                  (mul_assoc (g * x) g⁻¹ g).symm))).trans
              ((congrArg (· * g⁻¹) (mul_assoc (g * x * g⁻¹) g y)).trans
                (mul_assoc (g * x * g⁻¹) (g * y) g⁻¹))
          continuous_toFun :=
            (continuous_const.mul continuous_id).mul continuous_const }
      inv := ProfiniteGrp.ofHom
        { toFun := fun x => g⁻¹ * x * g
          map_one' := (congrArg (· * g) (mul_one g⁻¹)).trans (inv_mul_cancel g)
          map_mul' := fun x y =>
            ((congrArg (· * g) (mul_assoc g⁻¹ x y).symm).trans
              (congrArg (fun z => z * y * g)
                (((mul_one (g⁻¹ * x)).symm.trans
                  (congrArg ((g⁻¹ * x) * ·) (mul_inv_cancel g).symm)).trans
                  (mul_assoc (g⁻¹ * x) g g⁻¹).symm))).trans
              ((congrArg (· * g) (mul_assoc (g⁻¹ * x * g) g⁻¹ y)).trans
                (mul_assoc (g⁻¹ * x * g) (g⁻¹ * y) g))
          continuous_toFun :=
            (continuous_const.mul continuous_id).mul continuous_const }
      hom_inv_id := ProfiniteGrp.Hom.ext <| ContinuousMonoidHom.ext fun x =>
        (congrArg (· * g)
          ((mul_assoc g⁻¹ (g * x) g⁻¹).symm.trans
            (congrArg (· * g⁻¹) ((mul_assoc g⁻¹ g x).symm.trans
              ((congrArg (· * x) (inv_mul_cancel g)).trans (one_mul x)))))).trans
          ((mul_assoc x g⁻¹ g).trans ((congrArg (x * ·) (inv_mul_cancel g)).trans (mul_one x)))
      inv_hom_id := ProfiniteGrp.Hom.ext <| ContinuousMonoidHom.ext fun x =>
        (congrArg (· * g⁻¹)
          ((mul_assoc g (g⁻¹ * x) g).symm.trans
            (congrArg (· * g) ((mul_assoc g g⁻¹ x).symm.trans
              ((congrArg (· * x) (mul_inv_cancel g)).trans (one_mul x)))))).trans
          ((mul_assoc x g g⁻¹).trans ((congrArg (x * ·) (mul_inv_cancel g)).trans (mul_one x))) }
  map_one' := Aut.ext <| ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (· * (1 : P)⁻¹) (one_mul x)).trans
      ((congrArg (x * ·) inv_one).trans (mul_one x))
  map_mul' g h := Aut.ext <| ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg ((g * h * x) * ·) (mul_inv_rev g h)).trans
      ((congrArg (· * (h⁻¹ * g⁻¹)) (mul_assoc g h x)).trans
        (((mul_assoc g (h * x) (h⁻¹ * g⁻¹)).trans
          (congrArg (g * ·) (mul_assoc (h * x) h⁻¹ g⁻¹).symm)).trans
            (mul_assoc g (h * x * h⁻¹) g⁻¹).symm))

noncomputable def innSubgroup : Subgroup (Aut FreeGrp2Hat) :=
  (innerAutHom FreeGrp2Hat).range

instance instNormalInnSubgroup : innSubgroup.Normal where
  conj_mem _ hn φ :=
    Exists.elim hn fun g hg =>
      ⟨φ.hom g,
        Aut.ext <| ConcreteCategory.hom_ext _ _ fun x =>
          (congrArg (φ.hom g * x * ·) (map_inv φ.hom.hom g).symm).trans
            ((congrArg (· * φ.hom g⁻¹)
              ((congrArg (φ.hom g * ·)
                (show φ.hom (φ.inv x) = x from
                  ConcreteCategory.congr_hom φ.inv_hom_id x).symm).trans
                  (map_mul φ.hom.hom g (φ.inv x)).symm)).trans
              ((map_mul φ.hom.hom (g * φ.inv x) g⁻¹).symm.trans
                (congrArg (fun ψ : Aut FreeGrp2Hat => φ.hom (ψ.hom (φ.inv x))) hg)))⟩

noncomputable abbrev OutFreeGrp2Hat : Type := Aut FreeGrp2Hat ⧸ innSubgroup

noncomputable def ioutSubgroup : Subgroup OutFreeGrp2Hat :=
  iautSubgroup.map (QuotientGroup.mk' innSubgroup)

noncomputable def nielsenOutSubgroup : Subgroup OutFreeGrp2Hat :=
  nielsenSubgroup.map (QuotientGroup.mk' innSubgroup)

noncomputable def nielsenIOutSubgroup : Subgroup OutFreeGrp2Hat :=
  ioutSubgroup ⊓ nielsenOutSubgroup

abbrev Alt5 : Type := alternatingGroup (Fin 5)

def IsA5Cover (U : OpenNormalSubgroup FreeGrp2Hat) : Prop :=
  Nonempty ((FreeGrp2Hat ⧸ U.toSubgroup) ≃* Alt5)

def A5Cover : Type := {U : OpenNormalSubgroup FreeGrp2Hat // IsA5Cover U}

def basicComm : FreeGrp2 :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

def IsOrderThreeCover (U : A5Cover) : Prop :=
  orderOf (QuotientGroup.mk' U.1.toSubgroup (freeGrp2Eta basicComm)) = 3

def IsOrderFiveCover (U : A5Cover) : Prop :=
  orderOf (QuotientGroup.mk' U.1.toSubgroup (freeGrp2Eta basicComm)) = 5

def comapOpenNormal {P : ProfiniteGrp.{0}} (ψ : Aut P) (U : OpenNormalSubgroup P) :
    OpenNormalSubgroup P where
  toOpenSubgroup := U.toOpenSubgroup.comap ψ.hom.hom.toMonoidHom ψ.hom.hom.continuous_toFun
  isNormal' := U.isNormal'.comap ψ.hom.hom.toMonoidHom

def quotientComapMulEquiv {P : ProfiniteGrp.{0}} (ψ : Aut P) (U : OpenNormalSubgroup P) :
    (P ⧸ (comapOpenNormal ψ U).toSubgroup) ≃* (P ⧸ U.toSubgroup) where
  toFun := QuotientGroup.map (comapOpenNormal ψ U).toSubgroup U.toSubgroup
    ψ.hom.hom.toMonoidHom (fun _ hx => hx)
  invFun := QuotientGroup.lift U.toSubgroup
    ((QuotientGroup.mk' (comapOpenNormal ψ U).toSubgroup).comp ψ.inv.hom.toMonoidHom)
    (fun x hx => (QuotientGroup.eq_one_iff _).mpr
      (show ψ.hom (ψ.inv x) ∈ U.1 from
        (ConcreteCategory.congr_hom ψ.inv_hom_id x).symm ▸ hx))
  left_inv q := Quotient.inductionOn' q fun x =>
    congrArg (QuotientGroup.mk' (comapOpenNormal ψ U).toSubgroup)
      (ConcreteCategory.congr_hom ψ.hom_inv_id x)
  right_inv q := Quotient.inductionOn' q fun x =>
    congrArg (QuotientGroup.mk' U.toSubgroup)
      (ConcreteCategory.congr_hom ψ.inv_hom_id x)
  map_mul' := map_mul _

noncomputable def coverMonodromy : Aut FreeGrp2Hat →* Perm A5Cover where
  toFun φ :=
    { toFun := fun U =>
        ⟨comapOpenNormal φ⁻¹ U.1,
          U.2.map fun e => (quotientComapMulEquiv φ⁻¹ U.1).trans e⟩
      invFun := fun U =>
        ⟨comapOpenNormal φ U.1,
          U.2.map fun e => (quotientComapMulEquiv φ U.1).trans e⟩
      left_inv := fun U => Subtype.ext <| OpenNormalSubgroup.ext <| Set.ext fun x =>
        Iff.of_eq <| congrArg (· ∈ U.1) (show φ.inv (φ.hom x) = x from
          ConcreteCategory.congr_hom φ.hom_inv_id x)
      right_inv := fun U => Subtype.ext <| OpenNormalSubgroup.ext <| Set.ext fun x =>
        Iff.of_eq <| congrArg (· ∈ U.1) (show φ.hom (φ.inv x) = x from
          ConcreteCategory.congr_hom φ.inv_hom_id x) }
  map_one' := Perm.ext fun _ => Subtype.ext <| OpenNormalSubgroup.ext <| Set.ext fun _ => Iff.rfl
  map_mul' _ _ := Perm.ext fun _ => Subtype.ext <| OpenNormalSubgroup.ext <|
    Set.ext fun _ => Iff.rfl

def blockStabilizer : Subgroup (Perm A5Cover) where
  carrier := {σ : Perm A5Cover | ∀ U : A5Cover, IsOrderThreeCover (σ U) ↔ IsOrderThreeCover U}
  one_mem' _ := Iff.rfl
  mul_mem' {_ τ} hσ hτ U := (hσ (τ U)).trans (hτ U)
  inv_mem' {σ} hσ U := (hσ (σ⁻¹ U)).symm.trans (Iff.of_eq (congrArg IsOrderThreeCover
    (σ.apply_symm_apply U)))

def restrictOrderThree : blockStabilizer →* Perm {U : A5Cover // IsOrderThreeCover U} where
  toFun σ :=
    { toFun := fun U => ⟨σ.1 U.1, (σ.2 U.1).mpr U.2⟩
      invFun := fun U => ⟨σ.1⁻¹ U.1, (blockStabilizer.inv_mem σ.2 U.1).mpr U.2⟩
      left_inv := fun U => Subtype.ext (σ.1.symm_apply_apply U.1)
      right_inv := fun U => Subtype.ext (σ.1.apply_symm_apply U.1) }
  map_one' := Perm.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Perm.ext fun _ => Subtype.ext rfl

def restrictNotOrderThree : blockStabilizer →* Perm {U : A5Cover // ¬ IsOrderThreeCover U} where
  toFun σ :=
    { toFun := fun U => ⟨σ.1 U.1, mt (σ.2 U.1).mp U.2⟩
      invFun := fun U => ⟨σ.1⁻¹ U.1, mt (blockStabilizer.inv_mem σ.2 U.1).mp U.2⟩
      left_inv := fun U => Subtype.ext (σ.1.symm_apply_apply U.1)
      right_inv := fun U => Subtype.ext (σ.1.apply_symm_apply U.1) }
  map_one' := Perm.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Perm.ext fun _ => Subtype.ext rfl

noncomputable def evenBlockSubgroup (hfin : Fintype A5Cover) : Subgroup (Perm A5Cover) :=
  let _ : Fintype A5Cover := hfin
  let _ : DecidableEq A5Cover := Classical.decEq A5Cover
  let _ : DecidablePred IsOrderThreeCover := Classical.decPred IsOrderThreeCover
  (((alternatingGroup {U : A5Cover // IsOrderThreeCover U}).comap restrictOrderThree) ⊓
    ((alternatingGroup {U : A5Cover // ¬ IsOrderThreeCover U}).comap restrictNotOrderThree)).map
      blockStabilizer.subtype

def IsProfiniteUnit (u : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → Nat.Coprime (u n) n ∧ ∀ m : ℕ, 0 < m → m ∣ n → u n % m = u m % m

def IsPuncturePreserving (φ : Aut FreeGrp2Hat) : Prop :=
  ∃ (u : ℕ → ℕ) (g : FreeGrp2Hat), IsProfiniteUnit u ∧
    ∀ U : OpenNormalSubgroup FreeGrp2Hat,
      QuotientGroup.mk' U.toSubgroup (φ.hom (freeGrp2Eta basicComm)) =
        QuotientGroup.mk' U.toSubgroup
          (g * (freeGrp2Eta basicComm) ^ (u (Nat.card (FreeGrp2Hat ⧸ U.toSubgroup))) * g⁻¹)

def IsSubnormalOfDefect {G : Type*} [Group G] : ℕ → Subgroup G → Subgroup G → Prop
  | 0, H, K => H = K
  | d + 1, H, K =>
      ∃ M : Subgroup G, H ≤ M ∧ M ≤ K ∧ (H.subgroupOf M).Normal ∧ IsSubnormalOfDefect d M K

theorem freeGrp2Eta_injective : Function.Injective freeGrp2Eta := by
  sorry

theorem isTopologicalGroup_aut (P : ProfiniteGrp.{0}) : IsTopologicalGroup (Aut P) := by
  sorry

theorem t2_and_totallyDisconnected_aut (P : ProfiniteGrp.{0}) :
    T2Space (Aut P) ∧ TotallyDisconnectedSpace (Aut P) := by
  sorry

theorem mem_nielsenSubgroup_iff (φ : Aut FreeGrp2Hat) :
    φ ∈ nielsenSubgroup ↔
      φ ∈ closure (Set.range toProfiniteAut) ∧
        ∀ U : OpenNormalSubgroup FreeGrp2Hat,
          ∃ α : Aut (GrpCat.of FreeGrp2),
            (∀ x : FreeGrp2Hat,
              (φ.hom x)⁻¹ * (toProfiniteAut α).hom x ∈ U.toSubgroup) ∧
            (∀ x : FreeGrp2Hat,
              (φ.inv x)⁻¹ * (toProfiniteAut α).inv x ∈ U.toSubgroup) := by
  sorry

theorem compactSpace_aut_and_existsUnique_asadaHom :
    CompactSpace (Aut FreeGrp2Hat) ∧
      ∃! ι : AutFreeGrp2Hat →* Aut FreeGrp2Hat,
        Continuous ι ∧ ι.comp autFreeGrp2Eta = toProfiniteAut ∧ ι.range = nielsenSubgroup := by
  sorry

theorem iautSubgroup_normal : iautSubgroup.Normal := by
  sorry

theorem iautSubgroup_characterizations :
    (∃ abAut : Aut FreeGrp2Hat →* Aut ZHat2,
      (∀ φ : Aut FreeGrp2Hat, φ.hom ≫ abelHom = abelHom ≫ (abAut φ).hom) ∧
      abAut.ker = iautSubgroup) ∧
    (∀ φ : Aut FreeGrp2Hat, φ ∈ iautSubgroup ↔
      ∀ x : FreeGrp2Hat,
        (φ.hom x)⁻¹ * x ∈ (commutator FreeGrp2Hat).topologicalClosure) := by
  sorry

theorem innSubgroup_le_nielsenIAutSubgroup : innSubgroup ≤ nielsenIAutSubgroup := by
  sorry

theorem existsUnique_basisScalingAut (u : ℕ → ℕ) (hu : IsProfiniteUnit u) :
    ∃! φ : Aut FreeGrp2Hat,
      ∀ U : OpenNormalSubgroup FreeGrp2Hat,
        QuotientGroup.mk' U.toSubgroup (φ.hom (freeGrp2Eta (FreeGroup.of 0))) =
          (QuotientGroup.mk' U.toSubgroup (freeGrp2Eta (FreeGroup.of 0))) ^
            (u (Nat.card (FreeGrp2Hat ⧸ U.toSubgroup))) ∧
        QuotientGroup.mk' U.toSubgroup (φ.hom (freeGrp2Eta (FreeGroup.of 1))) =
          QuotientGroup.mk' U.toSubgroup (freeGrp2Eta (FreeGroup.of 1)) := by
  sorry

noncomputable def basisScalingAut (u : ℕ → ℕ) (hu : IsProfiniteUnit u) : Aut FreeGrp2Hat :=
  (existsUnique_basisScalingAut u hu).exists.choose

theorem mulAut_alt5_equiv_perm5 : Nonempty (MulAut Alt5 ≃* Perm (Fin 5)) := by
  sorry

theorem card_a5_generating_pairs :
    Nat.card {p : Alt5 × Alt5 // Subgroup.closure ({p.1, p.2} : Set Alt5) = ⊤} = 2280 := by
  sorry

theorem exists_a5CoverEquiv :
    ∃ e : A5Cover ≃ Fin 19,
      ∀ U : A5Cover,
        (IsOrderThreeCover U ↔ (e U).val < 9) ∧
        (IsOrderFiveCover U ↔ 9 ≤ (e U).val) := by
  sorry

noncomputable abbrev a5CoverFintype : Fintype A5Cover :=
  Fintype.ofEquiv (Fin 19) exists_a5CoverEquiv.choose.symm

theorem card_and_higman_partition_a5Cover :
    Nat.card A5Cover = 19 ∧
      Nat.card {U : A5Cover // IsOrderThreeCover U} = 9 ∧
      Nat.card {U : A5Cover // IsOrderFiveCover U} = 10 ∧
      (∀ U : A5Cover, IsOrderFiveCover U ↔ ¬ IsOrderThreeCover U) := by
  sorry

theorem isOpen_ker_and_inn_le_ker_coverMonodromy :
    IsOpen (coverMonodromy.ker : Set (Aut FreeGrp2Hat)) ∧
      innSubgroup ≤ coverMonodromy.ker := by
  sorry

theorem blockStabilizer_and_evenBlockSubgroup_structure :
    Nonempty (blockStabilizer ≃* Perm (Fin 9) × Perm (Fin 10)) ∧
      Nonempty (evenBlockSubgroup a5CoverFintype ≃*
        alternatingGroup (Fin 9) × alternatingGroup (Fin 10)) ∧
      Nat.card (evenBlockSubgroup a5CoverFintype) = 329204736000 ∧
      evenBlockSubgroup a5CoverFintype ≤ blockStabilizer ∧
      ((evenBlockSubgroup a5CoverFintype).subgroupOf blockStabilizer).Normal ∧
      ((evenBlockSubgroup a5CoverFintype).subgroupOf blockStabilizer).index = 4 := by
  sorry

theorem nielsenSubgroup_monodromy :
    nielsenSubgroup.map coverMonodromy = blockStabilizer := by
  sorry

theorem nielsenIAutSubgroup_monodromy_and_inn_index :
    nielsenIAutSubgroup.map coverMonodromy = evenBlockSubgroup a5CoverFintype ∧
      innSubgroup < nielsenIAutSubgroup ∧
      ((innSubgroup.subgroupOf nielsenIAutSubgroup).index = 0 ∨
        329204736000 ≤ (innSubgroup.subgroupOf nielsenIAutSubgroup).index) ∧
      ∃ emb : Fin 329204736000 → nielsenIAutSubgroup ⧸ innSubgroup.subgroupOf nielsenIAutSubgroup,
        Function.Injective emb := by
  sorry

theorem exists_profiniteUnit_mod_five (a : ℕ) (ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) :
    ∃ u : ℕ → ℕ, IsProfiniteUnit u ∧ u 5 % 5 = a := by
  sorry

theorem basisScaling_mod_five_dichotomy (u : ℕ → ℕ) (hu : IsProfiniteUnit u) :
    ((coverMonodromy (basisScalingAut u hu) ∈
          Subgroup.normalizer (evenBlockSubgroup a5CoverFintype : Set (Perm A5Cover)) ↔
        (u 5 % 5 = 1 ∨ u 5 % 5 = 4)) ∧
      (coverMonodromy (basisScalingAut u hu) ∈ blockStabilizer ↔
        (u 5 % 5 = 1 ∨ u 5 % 5 = 4)) ∧
      (coverMonodromy (basisScalingAut u hu) ∈ evenBlockSubgroup a5CoverFintype ↔
        (u 60 % 30 = 1 ∨ u 60 % 30 = 19))) ∧
    ((u 5 % 5 = 2 ∨ u 5 % 5 = 3) →
      Nat.card {U : A5Cover // IsOrderThreeCover U ∧
        IsOrderThreeCover (coverMonodromy (basisScalingAut u hu) U)} = 4 ∧
      Nat.card {U : A5Cover // IsOrderThreeCover U ∧
        IsOrderFiveCover (coverMonodromy (basisScalingAut u hu) U)} = 5 ∧
      ∃ φ ∈ nielsenIAutSubgroup,
        basisScalingAut u hu * φ * (basisScalingAut u hu)⁻¹ ∈ iautSubgroup ∧
        basisScalingAut u hu * φ * (basisScalingAut u hu)⁻¹ ∉ nielsenSubgroup) := by
  sorry

theorem mathoverflow_265137 : ¬ (iautSubgroup ⊓ nielsenSubgroup).Normal := by
  sorry

theorem full_monodromy_non_subnormality_and_index_bounds :
    let altCov : Subgroup (Perm A5Cover) :=
      @alternatingGroup A5Cover a5CoverFintype (Classical.decEq A5Cover)
    let KI : Subgroup iautSubgroup := nielsenIAutSubgroup.subgroupOf iautSubgroup
    let ncAut : Subgroup (Aut FreeGrp2Hat) := Subgroup.normalClosure nielsenIAutSubgroup
    let ncIAut : Subgroup iautSubgroup := Subgroup.normalClosure KI
    coverMonodromy.range = ⊤ ∧
      (ncIAut.map iautSubgroup.subtype).map coverMonodromy = altCov ∧
      ncAut.map coverMonodromy = altCov ∧
      ¬ KI.Normal ∧
      ¬ nielsenSubgroup.Normal ∧
      ¬ nielsenIOutSubgroup.Normal ∧
      ¬ (nielsenIOutSubgroup.subgroupOf ioutSubgroup).Normal ∧
      ¬ nielsenOutSubgroup.Normal ∧
      (∀ d : ℕ, ¬ IsSubnormalOfDefect d nielsenIAutSubgroup iautSubgroup ∧
        ¬ IsSubnormalOfDefect d nielsenIAutSubgroup ⊤ ∧
        ¬ IsSubnormalOfDefect d nielsenSubgroup ⊤ ∧
        ¬ IsSubnormalOfDefect d nielsenIOutSubgroup ioutSubgroup ∧
        ¬ IsSubnormalOfDefect d nielsenIOutSubgroup ⊤ ∧
        ¬ IsSubnormalOfDefect d nielsenOutSubgroup ⊤) ∧
      Subgroup.normalizer (evenBlockSubgroup a5CoverFintype : Set (Perm A5Cover)) =
        blockStabilizer ∧
      blockStabilizer.index = 92378 ∧
      Nat.choose 19 9 = 92378 ∧
      ((Subgroup.normalizer (nielsenIAutSubgroup : Set (Aut FreeGrp2Hat))).index = 0 ∨
        92378 ≤ (Subgroup.normalizer (nielsenIAutSubgroup : Set (Aut FreeGrp2Hat))).index) ∧
      ((Subgroup.normalizer (KI : Set iautSubgroup)).index = 0 ∨
        92378 ≤ (Subgroup.normalizer (KI : Set iautSubgroup)).index) ∧
      ((Subgroup.normalizer (nielsenSubgroup : Set (Aut FreeGrp2Hat))).index = 0 ∨
        92378 ≤ (Subgroup.normalizer (nielsenSubgroup : Set (Aut FreeGrp2Hat))).index) ∧
      ((nielsenIAutSubgroup.subgroupOf ncAut).index = 0 ∨
        184756 ≤ (nielsenIAutSubgroup.subgroupOf ncAut).index) ∧
      ((KI.subgroupOf ncIAut).index = 0 ∨ 184756 ≤ (KI.subgroupOf ncIAut).index) := by
  sorry

theorem puncturePreserving_monodromy_contrast :
    (∀ φ : Aut FreeGrp2Hat, IsPuncturePreserving φ →
      coverMonodromy φ ∈ blockStabilizer ∧
        coverMonodromy φ ∈
          Subgroup.normalizer (evenBlockSubgroup a5CoverFintype : Set (Perm A5Cover))) ∧
      (∀ α : Aut (GrpCat.of FreeGrp2), IsPuncturePreserving (toProfiniteAut α)) ∧
      (∀ g : FreeGrp2Hat, IsPuncturePreserving (innerAutHom FreeGrp2Hat g)) ∧
      (∀ (u : ℕ → ℕ) (hu : IsProfiniteUnit u),
        (u 5 % 5 = 2 ∨ u 5 % 5 = 3) → ¬ IsPuncturePreserving (basisScalingAut u hu)) := by
  sorry

end Mathoverflow265137

end
