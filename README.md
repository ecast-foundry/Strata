# Columnar G-Sets — Formalización en Lean 4

Formalización en Lean 4 + Mathlib del artículo **`CG-Sets.tex`**
(*Orbits of Columnar G-Sets: Canonical Forms, Burnside Enumeration, and the JAM Case Study*, Castillo).

---

## 1. Estado actual

**Cero `sorry`. Teorema 5.7 demostrado para todo `n ≥ 2` (las 4 opciones binarias) + marco general `ColumnarSpec` (P arbitrario) + 10 subgroup classes + tabla de marcas 10×10.**

```
$ lake build ColumnarGSets columnar_gsets_main
Build completed successfully (6307 jobs).
```

- `grep -rn "sorry" ColumnarGSets/` devuelve vacío.
- Teorema 3.10 (unicidad de `κ`, caracterización por columnas).
- Teorema 5.7 para todo `n ≥ 2` (8 opciones); número de configuraciones para todo `n` (`ClosedForms.lean`).
- Tabla de marcas del paper (`tab:fixed`) demostrada para todo `n` (`Burnside/Marks.lean`).
- 6 clases de conjugación de **elementos** de `G` formalizadas (ADR-0009).
- 10 clases de conjugación de **subgrupos** de `G` formalizadas (ADR-0014).
- Tabla de marcas 10×10 (`App. tab:marks`) verificada (`MarksTable.lean`).

**Nota**: el Teorema 5.7 está demostrado para **todo** `n ≥ 2` en `Instances/JAM/Enumeration.lean` (`card_orbits_PL/BPL/BU/BBU`), vía Burnside y el conteo de puntos fijos por ciclos del marco general. El perfil finito de cada opción (12 elementos de `G`, sin dependencia de `n`) se calcula sobre el grupo (`orbitFix`) y lo verifica el kernel (`decide +kernel`): el Teorema 5.7 (8 opciones) y la Prop. 5.10 dependen **solo de los axiomas estándar**, sin `native_decide`, y `Audit/Axioms.lean` hace fallar el build si eso cambia. Desde 2026-12-01 ningún módulo usa `native_decide`: los valores numéricos (`n = 2..8`) son corolarios.

---

## 2. Estructura del proyecto

```
ColumnarGSets/
  Framework/
    Flip.lean           specs con inversion de capas (K = Z/2): Burnside y perfiles genericos
    Spec.lean           ColumnarSpec: P general (S_r como caso), K, filas validas (ADR-0015)
    Involution.lean     Homomorfismo Z/2 ->* G a partir de una involucion
    Canonical.lean      kappa para cualquier accion finita: Teo 3.9 general, kappaList = kappa
    Product.lean        kappa para P x K = min sobre K de kappa_P (Teo 3.11, cualquier P)
    Bridge.lean         multiconjuntos iguales <-> permutacion (cualquier dominio finito)
    ListPermEquiv.lean  CONTRIBUCION: puente List.Perm -> Equiv.Perm (n=3), generalizado por Bridge
    Columns.lean        Teo 3.10 para cualquier r; multiconjunto completo <-> P = S_r
    Filter.lean         filtro canonico (sec. 7): completo, no redundante; cuenta = numero de orbitas
    Cycles.lean         conteo de aplicaciones c . tau = f . c por ciclos de tau
    FixedPoints.lean    |Fix(g)| por ciclos de capas; Burnside para cualquier spec
    SubgroupLattice.lean subgrupos por generacion sobre un modelo de Cayley (mascaras de bits); marcas de G/S en el grupo
  Alphabets/
    Slots.lean          modelo de ranuras: alfabeto = configuraciones locales (Teorema A)
    RowOrbits.lean      filas validas = conjuntos de orbitas de filas; S_r: K-clases de multiconjuntos (Teorema B)
    Equivalence.lean    equivalencia por filas => por cadenas; las marcas ciclicas son invariantes (Teorema D)
    Marks.lean          Lema 4.5: dos G-conjuntos finitos son isomorfos syss tienen las mismas marcas
    SubgroupMarks.lean  marcas de subgrupos sobre cadenas (capas fijas o invertidas); formula general desde ternas de filas
    FlipMarks.lean      pruebas de (no) isomorfia para flip specs; dicotomia "iso syss n par"
    Minimal.lean        congruencia sintactica: alfabeto minimo de descripcion (Teorema C)
    Chirality.lean      split quiral/achiral (Burnside torcido por el signo, sec. 5.4)
    OrbitTypes.lean     las marcas se descomponen por orbitas; tipo de orbita; identidad del anillo de Burnside (generica)
    VerticalSlots.lean  buckling vertical con 2L+1 alturas (L = 1 es JAM)
  Audit/
    Axioms.lean         Teo 5.7, Prop 5.10, marcas, isos y tipos de orbita JAM, subgrupos y tablas de marcas, celdas cuadrada y rectangular: solo axiomas estandar (falla el build si cambia)
  Core/
    Chain.lean          Chain A r k (A, r, k libres, sin OptionType)
    Action.lean         MulAction (P × K) (Chain A r k) (P, K libres)
    Order.lean          piLexLe + chainLexLe + LinearOrder (Chain A r k)
  Orbits/
    Columns.lean        Chain.column, Chain.cols (sobre Fin r)
    Equivalence.lean    OrbitEquiv (P, K libres)
  Canonical/
    Computable.lean     kappaComputable con foldr
  Instances/
    JAM/
      Tokens.lean       Token, OptionType, Token.sign (el alfabeto de JAM)
      Spec.lean         JAM como ColumnarSpec (filas generadas)
      Canonical.lean    Teos 3.9 y 3.11 de JAM como corolarios del marco
      Columns.lean      Teo 3.10 de JAM como corolario del marco
      Enumeration.lean  Teo 5.7 para todo n >= 2 (4 opciones), via Burnside + ciclos
      Slots.lean        el alfabeto JAM es el de las ranuras {+, 0, -}, con 0 excluyendo +-
      RowOrbits.lean    las 4 opciones binarias como clases de multiconjuntos de tokens
      Extended.lean     opciones 5-8 (1H, 1T, Janus 1H, Janus 1T): filas, q, Teo 5.7
      Dichotomy.lean    Prop 5.10 completa: BPL ~ BU syss n par
      Minimal.lean      alfabetos minimos: 7 opciones minimas; en la 7 los pares Janus son intercambiables
      Filter.lean       el filtro sobre todas las cadenas validas devuelve el conteo del Teo 5.7
      Chirality.lean    quirales/achirales en JAM; esfericidad de las 10 clases (USCI-CF)
      ChainMarks.lean   marcas de los 10 subgrupos sobre X_n, todo n, 8 opciones (4 tablas)
      Isomorphisms.lean opcion 5 ~ BPL, 6 ~ BU, 7 ~ 8 para todo n
      SubgroupClassification.lean  todo subgrupo ~ exactamente un U_i; BBU ~ opcion 7
      OrbitTypes.lean   exponentes USCI-CF (orbitas por tipo) para todo n, 8 opciones
      Instances.lean    JAMK = Bool, LinearOrder (Token Unit), allElems
      ValidRows.lean    Alfabetos PL/BPL/BU/BBU + XPL/XBPL/XBU/XBBU
      ClosedForms.lean  numero de configuraciones (Teo 5.7) para todo n; valores n = 2..8
  Burnside/
    ElementClasses.lean   6 clases de conjugacion de **elementos** de G = S3 x Z/2
    SubgroupClasses.lean  10 clases de conjugacion de **subgrupos** de G (Burnside ring)
    CayleyGZ2.lean        modelo de Cayley de G; clasificacion de subgrupos por generacion
    Marks.lean            tab:fixed para todo n (4 opciones), corolario de card_fixed_jam
    MarksTable.lean       Tabla de marcas 10x10 (App. tab:marks)
    Enumeration.lean      formas cerradas del Teo 5.7 = sumas de Burnside, para todo n
  Instances/Square/
    Spec.lean           celda cuadrada: D4 sobre 4 esquinas; el Teo 3.10 falla
    Options.lean        opciones ilustrativas (adyacente/diagonal, planar/buckled)
    Subgroups.lean      27 clases de subgrupos de D4 x Z/2 y su tabla de marcas
    NonIso.lean         adyacente-planar y diagonal-buckled: mismos conteos, nunca isomorfos
  Instances/Rectangle/
    Spec.lean           celda rectangular: D2 = {1, r2, sr1, sr3} <= D4; el Teo 3.10 falla
    Options.lean        lado largo / lado corto / diagonal, planar y buckled; conteos para todo n
    NonIso.lean         planares: distintas dos a dos; buckled: isomorfas syss n par
    Subgroups.lean      16 subgrupos de D2 x Z/2 (abeliano, 16 clases) y su tabla de marcas
    OrbitTypes.lean     tipos de simetria de las 6 opciones y cuantas pilas hay de cada uno, todo n
Main.lean               Para lean_exe con supportInterpreter
ColumnarGSets.lean      Raiz del modulo
```

**Nota**: las 6 clases de conjugación de **elementos** son la entrada de
Burnside's lemma (§5.3, `tab:fixed`). Las 10 clases de conjugación de
**subgrupos** son la entrada del Burnside ring (§5.1–5.2, `tab:subgroups`).
Ambas están formalizadas (ADR-0009 y ADR-0014, respectivamente).

---

## 3. Contribución propia: `Framework/ListPermEquiv.lean`

El corazón de esta formalización es el **puente `List.Perm` → `Equiv.Perm`**
para tamaño 3. **Mathlib4 no lo tiene** (`List.Perm.equiv` no existe), así que
lo construimos nosotros:

```lean
lemma exists_perm_of_list_perm_3 [DecidableEq α] (a b : Fin 3 → α)
    (h : List.Perm [a 0, a 1, a 2] [b 0, b 1, b 2]) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, a (π.symm i) = b i
```

### Estrategia: 5 casos por multiplicidad

La prueba se desdobla según el patrón de igualdades en `b`:

1. **Constante** (`b 0 = b 1 = b 2`): `Equiv.Perm.refl`.
2. **Dos iguales** (`b 0 = b 1 ≠ b 2`): 3 subcasos, cerrados con
   `perm012.symm`, `Equiv.swap 1 2` o `1`.
3. **Dos iguales** (`b 1 = b 2 ≠ b 0`): 3 subcasos, análogo al caso 2.
4. **Dos iguales** (`b 0 = b 2 ≠ b 1`): 3 subcasos, análogo al caso 2.
5. **Todos distintos**: `Classical.choose` + `Equiv.ofBijective`.

En cada caso, la técnica clave es **localizar el único** (el valor de `b` que
aparece una sola vez) en `a` mediante el argumento de conteo:
`[a].count x = [b].count x`, así que el valor único en `b` aparece una vez
en `a`, y los otros dos valores de `a` son el duplicado.

### Uso y generalización

`exists_perm_of_list_perm_3` cerró la primera prueba del Teorema 3.10 para
JAM (`jamEquiv_iff_cols`, en la capa legacy ya retirada). Hoy el Teorema 3.10
se demuestra para cualquier `r` con `Framework/Bridge.lean`
(`exists_equiv_of_map_univ_eq`), que generaliza este lema de `Fin 3` a
cualquier dominio finito. `ListPermEquiv.lean` se conserva como resultado
independiente: solo depende de Mathlib.

---

## 4. Decisiones de diseño

### 4.1. `JAMK = Bool` (en lugar de `Multiplicative (ZMod 2)`)

`ZMod 2` arrastra la instancia `Field` (`noncomputable`), que bloquea
`native_decide` y `decide`. `Bool` con `Bool.xor` es nativo, decidible, y no
requiere `Classical`. La estructura de grupo es isomorfa a `ZMod 2`.

### 4.2. Acción planar vs buckled

El artículo distingue **PL/BPL** (planar, `K` solo flipea filas) de
**BU/BBU** (buckled, `K` flipea filas **y** sign-flipea tokens):

- **PL/BPL**: `applyG' (fun _ t => t)` — sign trivial.
- **BU/BBU**: `applyG' signFn2` — sign flip inline (sin depender de
  `Token.sign`, que es `def` no nativo).

### 4.3. `chainLexLe` por composición de `piLexLe`

`chainLexLe` se define recursivamente sobre `k`, con `piLexLe` en cada fila.
Reutiliza las 4 propiedades de `piLexLe` (`refl`, `antisymm`, `total`,
`trans`) para construir `chainLexLe_*` y la instancia
`LinearOrder (Chain A r k)`.

### 4.4. `kappaComputable` con `foldr`

La versión computable de `κ` usa `List.foldr` sobre `allElems` (lista
explícita de 12 elementos de `JAMP × JAMK`), en lugar de `Finset.min'`
(que es `noncomputable`).

### 4.5. `chainToNatList` para `native_decide` (histórico)

Desde 2026-12-01 la biblioteca no usa `native_decide` (las secciones 4.5,
4.7 y 4.8 describen la solución anterior); las comprobaciones finitas son
decisiones del kernel (`decide +kernel`), ver `docs/ROADMAP.md` §A.

`native_decide` no encuentra IR nativo para `DecidableEq (Token Unit)`
derivada. Solución: codificar cada cadena a `List ℕ` vía `tokenUnitRank`,
y hacer `dedup` sobre `List ℕ` (que usa `DecidableEq ℕ` nativo). Desbloquea
`native_decide` para `n = 5..8`.

### 4.6. `lean_exe` con `supportInterpreter := true`

`lakefile.toml` incluye un `lean_exe` con `supportInterpreter := true`,
que compila toda la librería con IR de intérprete, necesario para
`native_decide`.

### 4.7. Reps locales en `Marks.lean` y `Enumeration.lean` (histórico)

`native_decide` no accede a `def` cross-module en su contexto `meta`. Las
reps (`repE_L`, `repV_L`, etc.) y las funciones de cómputo (`fixCountPL`,
`burnsideSumPL`, etc.) se definen localmente como `abbrev`, lo que fuerza
inlinización y evita la dependencia de IR cross-module.

### 4.8. `public meta import` para `native_decide` (histórico)

Donde `native_decide` acceda a instancias de otro módulo, se usa `public meta import` para
que el contexto `meta` de `native_decide` vea las instancias
(`DecidableEq GZ2`, etc.). Mismo patrón que ADR-0006.

---

## 5. Estado por teorema del paper

| Teorema | Archivo | Estado |
|---|---|---|
| Lema 3.2 (`G ≅ S₃ × ℤ/2`, `\|G\| = 12`) | `Instances/JAM/Canonical.lean` (`Gs`), `Instances/JAM/Enumeration.lean` (`card_Gs`) | ✅ |
| Lema 3.5 (`~` es equivalencia) | `Orbits/Equivalence.lean` (`orbitEquiv_equivalence`); `JamEquiv` en `Instances/JAM/Canonical.lean` | ✅ |
| Teo 3.9 (unicidad de `κ`) | `Framework/Canonical.lean` (general), `Instances/JAM/Canonical.lean` | ✅ **general** |
| Teo 3.10 (`jamEquiv_iff_cols`) | `Framework/Columns.lean` (cualquier `r`), `Instances/JAM/Columns.lean` | ✅ **general** |
| Teo 3.11 (parte estructural) | `Framework/Product.lean` (cualquier `P`), `Instances/JAM/Canonical.lean` | ✅ **general** |
| Burnside general | `Framework/FixedPoints.lean` (`burnside_cycles`), `Framework/Flip.lean` | ✅ **general** |
| Teo 5.7 (formas cerradas) | `Instances/JAM/Enumeration.lean` | ✅ **todo `n ≥ 2`** |
| Modelo semántico PL | `Instances/JAM/Spec.lean` (`plRows`, `card_plRows`) | ✅ |
| Tabla de marcas (`tab:fixed`) | `Marks.lean` | ✅ **4 opciones** |
| 6 clases de conjugación de **elementos** de `G` | `ElementClasses.lean` | ✅ |
| 10 clases de conjugación de **subgrupos** de `G` | `SubgroupClasses.lean` | ✅ |
| Tabla de marcas 10×10 (`App. tab:marks`) | `MarksTable.lean` | ✅ (kernel, modelo de Cayley) |
| `Lemma 4.5` (clasificación por marks) | `Alphabets/Marks.lean` | ✅ **general** (cualquier grupo finito y G-conjuntos finitos) |
| Prop. 5.10 (BPL/BU dichotomy) | `Instances/JAM/Dichotomy.lean` (`prop_5_10`) | ✅ **completa**: isomorfos syss `n` par |
| Tabla de marcas de `X_n` (todos los subgrupos, todo `n`, 8 opciones) | `Instances/JAM/ChainMarks.lean` | ✅ (generaliza `tab:marks-k2`) |
| Opción 5 ≅ BPL, 6 ≅ BU, BBU ≅ 7 ≅ 8 como G-conjuntos, todo `n` | `Instances/JAM/Isomorphisms.lean`, `SubgroupClassification.lean` | ✅ (nuevo): las 8 opciones son 4 espacios de configuración |
| Clasificación de subgrupos de `G` (`lem:subgroups`): todo subgrupo es conjugado de exactamente un `Uᵢ` | `Instances/JAM/SubgroupClassification.lean` | ✅ |
| USCI-CF (`rem:usci-cf`): multiplicidades de cada tipo de órbita, todo `n ≥ 2`, 8 opciones | `Instances/JAM/OrbitTypes.lean` (`usci_*`) | ✅ (el paper lo dejaba abierto) |
| Celda cuadrada (`P = D₄`, buckling vertical): el Teo 3.10 falla; opciones ilustrativas con conteos para todo `n`; 27 clases de subgrupos de `D₄ × ℤ/2`, tabla de marcas y Lema 4.5; adyacente-planar ≇ diagonal-buckled para todo `n ≥ 1` pese a contar igual | `Instances/Square/` | ✅ (primera instancia con `P < S_r`) |
| Celda rectangular (`P = D₂ ≤ D₄`, `|G| = 8`): lado largo y lado corto se separan; en cada familia las tres opciones cuentan igual; planares: nunca isomorfas; buckled: isomorfas syss `n` par; 16 subgrupos de `D₂ × ℤ/2` (abeliano), tabla de marcas 16 × 16 con forma cerrada y Lema 4.5; tipos de simetría de las 6 opciones para todo `n` | `Instances/Rectangle/`, `Alphabets/FlipMarks.lean` | ✅ |
| Teo `thm:chiral-split` (quiral/achiral, §5.4) | `Alphabets/Chirality.lean`, `Instances/JAM/Chirality.lean` | ✅ **general**; esfericidad de las 10 clases |
| Opciones 5–8 (extendidas: 1H, 1T, Janus 1H, Janus 1T) | `Instances/JAM/Extended.lean` | ✅ **filas, q, Teo 5.7 para todo `n ≥ 2`** |
| Algoritmo de filtrado (§7) | `Framework/Filter.lean`, `Instances/JAM/Filter.lean` | ✅ **corrección general** (completo, no redundante, mismo resultado con κ computable y rápida; cuenta = |X/G|) |
| **Puente `List.Perm → Equiv.Perm`** | `ListPermEquiv.lean` | ✅ **contribución** |

### Validación numérica (Teorema 5.7)

| n | PL | BPL/BU | BBU |
|---|---|---|---|
| 2 | 2 | 5 | 16 |
| 3 | 4 | 21 | 144 |
| 4 | 10 | 120 | 1776 |
| 5 | 25 | 666 | 20736 |
| 6 | 70 | 3960 | 249408 |
| 7 | 196 | 23436 | 2985984 |
| 8 | 574 | 140400 | 35838720 |

Todos coinciden con el paper (Tabla 1 de~\cite{Arcudia2023}).
Son corolarios del Teorema 5.7 para todo `n` (`numOrbits_*`,
`numOrbits_values` en `Instances/JAM/ClosedForms.lean`); las sumas de
Burnside coinciden con las formas cerradas para todo `n`
(`burnsideSum*_eq`, `Burnside/Enumeration.lean`).

---

## 6. Comandos

```bash
# Build completo (librería y ejecutable)
lake build ColumnarGSets columnar_gsets_main

# Solo la librería
lake build ColumnarGSets

# Build con tope de memoria (8G por defecto; MEM_MAX=10G para cambiarlo):
# si se pasa, se mata el build en vez de congelar la máquina
tools/build-capped.sh                       # = ColumnarGSets columnar_gsets_main
tools/build-capped.sh ColumnarGSets.Foo.Bar # cualquier target

# Verificar que no hay sorry
grep -rn "sorry" ColumnarGSets/
```

---

## 7. Deuda documentada

### 7.1. Apéndice A (8 opciones canónicas)

✅ Resuelto. Las 8 opciones están formalizadas: 1–4 en
`Instances/JAM/Spec.lean`, 5–8 en `Instances/JAM/Extended.lean`, cada una
generada por una fila base. El Teorema 5.7 vale para todo `n ≥ 2` en las
8 (las opciones 5, 6, 7 y 8 comparten el perfil de BPL, BU, BBU y BBU).

### 7.2. Apéndice B (biyección BPL/BU)

✅ Resuelto. La proposición 5.10 está demostrada completa en
`Instances/JAM/Dichotomy.lean` (`prop_5_10`): para `n ≥ 2`, BPL ≅ BU como
G-conjuntos syss `n` es par. Para `n` impar, `v` fija cadenas de BPL y ninguna
de BU. Para `n` par, las marcas de todos los subgrupos coinciden
(`Alphabets/SubgroupMarks.lean`) y el Lema 4.5 da el isomorfismo.

### 7.3. Formas cerradas algebraicas (para `n` arbitrario)

✅ Resuelto: `Instances/JAM/Enumeration.lean` y `Instances/JAM/Extended.lean`
demuestran el Teorema 5.7 para todo `n ≥ 2` en las 8 opciones.
Los valores para `n ≤ 8` son corolarios (`Instances/JAM/ClosedForms.lean`).

### 7.4. Burnside ring y tabla de marcas

El paper (§5.1–5.2) usa el Burnside ring y una tabla de marcas 10×10
correspondiente a las **10 clases de subgrupos** de `G = S₃ × ℤ/2`.
Las 10 clases de subgrupos están formalizadas en `SubgroupClasses.lean`
(ADR-0014). La **tabla de marcas 10×10** está verificada en
`MarksTable.lean`. El **Lema 4.5** (clasificación de G-sets por marks)
está pendiente.

### 7.5. USCI-CF y chiral/achiral split (§5.4)

✅ Resuelto el split quiral/achiral: `Alphabets/Chirality.lean` (general, para
cualquier subgrupo de índice 2) e `Instances/JAM/Chirality.lean` (fórmulas
explícitas; BPL y BU con el mismo split para todo `n`; BBU con `n` impar sin
configuraciones achirales; esfericidad de las 10 clases de subgrupos). El
monomio USCI-CF completo, que el paper dejaba abierto, está en
`Instances/JAM/OrbitTypes.lean`: multiplicidades de cada tipo de órbita para
todo `n ≥ 2` y las 8 opciones.

### 7.6. Migración de archivos legacy

✅ Resuelto (2026-12-01, ADR-0012). La capa legacy de la raíz (`Basic`,
`GroupAction`, `Equivalence`, `Canonical`, `ColumnMultisets`,
`KappaOptimal`, `Valid`, `Burnside`) y los placeholders `Algorithm.lean` y
`BPLBU.lean` se retiraron: todos sus resultados viven en `Framework/`,
`Instances/JAM/` y `Burnside/`. De `Basic.lean` sobrevive el alfabeto
(`Instances/JAM/Tokens.lean`); `ListPermEquiv.lean` pasó a `Framework/`.
Ya hay un solo tipo de cadena (`ColumnarSpec.Chain`, y `Core.Chain` para
las validaciones numéricas).

---

## 8. Historia de la formalización

- **Fase A**: migración al sistema de módulos; estructura general.
- **Fase B**: `Core/Action.lean`, `Orbits/Equivalence.lean`.
- **Fase C**: `Core/Order.lean`, `Canonical/Computable.lean`.
- **Fase D**: `Instances/JAM` (PL, `n = 2, 3, 4` verificados).
- **Cierre**: `ListPermEquiv.lean` (contribución propia) + `jamEquiv_iff_cols`.
- **Migración** (2026-12-01): se retira la capa legacy de la raíz (ADR-0012).
  **Cero `sorry`.**
- **Paso 1**: `chainLexLe_antisymm/total/trans`.
- **Paso 2**: `LinearOrder (Chain A r k)`.
- **Paso 3**: `native_decide` para `n=5..8` con `chainToNatList` y
  `supportInterpreter`. **Teorema 5.7 numérico completo.**
- **Paso 0 (paralelo)**: `ValidRows.lean` con 4 alfabetos binarios.
- **Paso 1 (Burnside)**: `ElementClasses.lean` con las 6 clases de
  conjugación de **elementos** de `G = S₃ × ℤ/2`.
- **Paso 2 (Burnside)**: `Marks.lean` con la tabla `tab:fixed` completa
  (4 opciones × 6 clases × 2 valores de `n`).
- **Paso 3 (Burnside)**: `Enumeration.lean` con Burnside numérico
  (26 verificaciones de `burnsideSum = closedFormNum`).
- **Paso 4 (Burnside ring)**: `SubgroupClasses.lean` con las 10 clases
  de conjugación de **subgrupos** de `G`.

Cada fase consolidó el progreso con un commit.

---

## 9. Próximos pasos

Ver `docs/ROADMAP.md` para el plan detallado. En orden de prioridad:

1. **Marco general `ColumnarSpec`** (§H del ROADMAP, ADR-0015): grupo de
   sitios `P` arbitrario (celdas cuadradas `D₄`, rectangulares `V₄`), con
   `S_r` (JAM) como caso particular.
2. **Celda cuadrada** (§I), pendiente de confirmar el doble buckling.
3. **BPL/BU dichotomy** (§B): Prop. 5.10 del paper.
4. **Teoría de alfabetos** (§I): teoremas C y D; celda cuadrada.
