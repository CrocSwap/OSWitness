/- FR0 v4 option (c): an independent copy of the fixed-base comb for the ECDSA/recoverable FR0 checks.
   Produced mechanically from Secp256k1/Generator.lean (scripts/gen_generator_check.py): every private definition
   and the precomputed table are duplicated under distinct names, so the check's G table is stored separately
   from the table signing uses. Public precomputation only (the table is a constant). -/
import Secp256k1.ScalarMul
import Secp256k1.Mixed

namespace Secp256k1

/-- Keep public initialization compact; this wrapper is outside the hot path. -/
@[noinline] private def checkFieldLiteral (a b c d : UInt64) : FE :=
  FE.ofWords ⟨a, b, c, d⟩

private structure CheckTable16 where
  p0 : Affine
  p1 : Affine
  p2 : Affine
  p3 : Affine
  p4 : Affine
  p5 : Affine
  p6 : Affine
  p7 : Affine
  p8 : Affine
  p9 : Affine
  p10 : Affine
  p11 : Affine
  p12 : Affine
  p13 : Affine
  p14 : Affine
  p15 : Affine

private structure CheckTable32 where
  low : CheckTable16
  high : CheckTable16

/-- One for unequal words, zero for equal words; no Boolean branch. -/
@[inline] private def checkNotEqualBit (a b : UInt64) : UInt64 :=
  let x := a ^^^ b
  (x ||| ((0 : UInt64) - x)) >>> (63 : UInt64)

/-- Read every table entry, allocating only the final coordinate records. -/
@[noinline] private def checkSelectTable16 (table : CheckTable16) (digit : UInt64) : Affine :=
  ⟨FE.lookup16 digit table.p0.x table.p1.x table.p2.x table.p3.x table.p4.x table.p5.x table.p6.x table.p7.x table.p8.x table.p9.x table.p10.x table.p11.x table.p12.x table.p13.x table.p14.x table.p15.x,
   FE.lookup16 digit table.p0.y table.p1.y table.p2.y table.p3.y table.p4.y table.p5.y table.p6.y table.p7.y table.p8.y table.p9.y table.p10.y table.p11.y table.p12.y table.p13.y table.p14.y table.p15.y,
   ((1 : UInt64) ^^^ (checkNotEqualBit digit 0)) &&& table.p0.infinityBit⟩

/-- Both halves are scanned; the high digit bit only controls scalar masks. -/
@[noinline] private def checkSelectTable32 (table : CheckTable32) (digit : UInt64) : Affine :=
  let low := checkSelectTable16 table.low (digit &&& (15 : UInt64))
  let high := checkSelectTable16 table.high (digit &&& (15 : UInt64))
  Affine.select ((digit >>> (4 : UInt64)) &&& (1 : UInt64)) low high

private def checkTable0 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0x59f2815b16f81798 0x029bfcdb2dce28d9 0x55a06295ce870b07 0x79be667ef9dcbbac, checkFieldLiteral 0x9c47d08ffb10d4b8 0xfd17b448a6855419 0x5da4fbfc0e1108a8 0x483ada7726a3c465, 0⟩,
    ⟨checkFieldLiteral 0xc44ee89e2a6dec0a 0xb2a31369b87a5ae9 0x3011aabc21c23e97 0xe60fce93b59e9ec5, checkFieldLiteral 0xe1f32cce69616821 0x1296891e44d23f0b 0x9db99f34f5793710 0xf7e3507399e59592, 0⟩,
    ⟨checkFieldLiteral 0x66e4faa04a2d4a34 0xeb9898ae79b97687 0xa420fee807eacf21 0xdefdea4cdb677750, checkFieldLiteral 0xcfb199f69e56eb77 0xced1f4a04a95c0f6 0xe997b0ead2a93dae 0x4211ab0694635168, 0⟩,
    ⟨checkFieldLiteral 0x0646e23fd5f51508 0xd8c39cabd5ac1ca1 0xea2a6e3e172de238 0x8282263212c609d9, checkFieldLiteral 0xd31b6eaff6e26caf 0x62d613ac2f7b17be 0x5e8256e830b60ace 0x11f8a8098557dfe4, 0⟩,
    ⟨checkFieldLiteral 0xf4e6c58868feef23 0x263458ce2d07566d 0xab0b4e8ddfa3efe7 0x90a80db6eb294b9e, checkFieldLiteral 0x442c76e92fcf91e6 0x5ee050b27bbd9681 0x87f21145d9e2936b 0x753c8b9f9754f18d, 0⟩,
    ⟨checkFieldLiteral 0x10758152439f943f 0x3ff705cf3d8eb910 0xc9c91effca154cde 0xa83d1893ba454e96, checkFieldLiteral 0x7516b51563ee2043 0xb4548da9925a056a 0x3ce267208d0461ac 0xb9a6c10d32c12d52, 0⟩,
    ⟨checkFieldLiteral 0x96434420e6c95dc9 0x055dcf31163897d9 0x7691a40431b0b672 0x64e1b1969f910297, checkFieldLiteral 0xdce94e329222550c 0x9bfb77d21cef371d 0xeb27fa26a9035b66 0xc16f60c7c11fc3c9, 0⟩,
    ⟨checkFieldLiteral 0x73fce5b551e5b739 0xe0b93833fd2222ed 0x72f99cc6c6fc846d 0x175e159f728b865a, checkFieldLiteral 0x6efa6ffee9fed695 0xacb5955add24345c 0xa4ef97a51ff71f5e 0xd3506e0d9e3c79eb, 0⟩,
    ⟨checkFieldLiteral 0x4de8edc6c292b03a 0xdcd104b5dcb8f2e7 0x1036dd7502bb973b 0x22ca50390e660f60, checkFieldLiteral 0xda5e915f646b11e8 0xcb6731bac403e58e 0x4416449a708fa0c9 0x86fd44711ef6b81e, 0⟩,
    ⟨checkFieldLiteral 0x31bee36755d84dc1 0x1b78a9eac3e66ae7 0x1f963c3fe2608137 0x690a306e5dd27467, checkFieldLiteral 0x44d02ea9df14ba13 0x1137d736e382fb52 0x9721f32aeadfe08c 0x89a5a1e15d2f3cf4, 0⟩,
    ⟨checkFieldLiteral 0xf4c7404889e27b51 0x9154a2f8478fa6d6 0xa7957268ada499ad 0xad8fda7914f9a236, checkFieldLiteral 0x6174e4be320e82ae 0x703b74f026063834 0xf76deffc05c3c933 0x9ca1d2ab1f7da6c6, 0⟩,
    ⟨checkFieldLiteral 0x6b548be6bd2e0eba 0x8f429c23652e9ce5 0xc312d922679fbe1b 0xefc9a35275581918, checkFieldLiteral 0x589617fd2b8f3ec7 0x7e031aec18d63b42 0xf4503935696aeec9 0x6a3980b45852e8da, 0⟩,
    ⟨checkFieldLiteral 0x040b66b0d21eb272 0x5677afe9f4726d96 0xee1ef139d7a58923 0x0b1937ea25995e55, checkFieldLiteral 0x5a993180cf043dd6 0x5585c503a8ea9919 0xe6c3e0ca5e44494c 0xd0f95a57544ac7cf, 0⟩,
    ⟨checkFieldLiteral 0x509e55f8f35d5527 0xaadb34947e6faf8c 0x82c8a00c04c5a0c9 0x0f36c86d6277f6d6, checkFieldLiteral 0x3047e650496719cf 0x2406fa505f1ada33 0xaa27a9dd8ac46a1a 0xbec57ca99709be4a, 0⟩,
    ⟨checkFieldLiteral 0xc06ee1bd3d1f70af 0x517a712d3da49664 0xa13fba71e3993cd7 0x7592aab5d43618dd, checkFieldLiteral 0x7d79d38616eaa410 0x7a9222ae977a1b45 0x5ac0aef1ccfa8ab2 0x554ee877af74284d, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0x526bad8f83ff4640 0x53441c7e55552ffe 0x99ceac05b6262ee0 0x363d90d447b00c9c, checkFieldLiteral 0x62003c7f3bee9de9 0x45b9a89008199ecb 0x953b445397f33631 0x04e273adfc732221, 0⟩,
    ⟨checkFieldLiteral 0x59de4e4dc5356876 0x995d268ece08076a 0x87a420b92c3c3135 0x23314d19b5eff3c3, checkFieldLiteral 0x74ed9c906769a871 0x71ac00bfa98c500a 0xecd1d2a7ba165996 0xfd254f9a8cc854af, 0⟩,
    ⟨checkFieldLiteral 0x81deeff6f7efbacb 0x479d8338b5844504 0x90319fe5587eb17c 0x5ce1951416c2840b, checkFieldLiteral 0x116e51131580a0a4 0xaccb351518bbaece 0x3ac446d67c44f7a6 0xb3d507b919168224, 0⟩,
    ⟨checkFieldLiteral 0x96bdbf940e8efdfe 0xf0d1a63f138543d9 0x9afda5998516270e 0xf95ee54ebd2e9e31, checkFieldLiteral 0x8a2e191f89a9f032 0xa0816848520a4639 0x460bbab881beb7cb 0x873e55c9fb8bc6bd, 0⟩,
    ⟨checkFieldLiteral 0x8310fcd1fb61854c 0x95e251f3e362573a 0xee70aacde0651948 0x398c9fcdb3c18e96, checkFieldLiteral 0xa42e763e7a0749c5 0xf079c55027be9687 0xb7d24701874f8c25 0xd242e70c4f9dc7cb, 0⟩,
    ⟨checkFieldLiteral 0x952673b050bb17d4 0xcb4346805440b951 0x5f5e2c491aa12122 0x571d1761d46fb86f, checkFieldLiteral 0x5028af8d8b80f3e2 0x69b108cd2050b47f 0x27043c108dbe7855 0x3d1238a1d538774e, 0⟩,
    ⟨checkFieldLiteral 0xda5da1b9300d998c 0x0607afdb4f692968 0x195ef212b5f03822 0x1ea5f5685a529cbd, checkFieldLiteral 0xa915aa6446c1525c 0xe04d9552a114b411 0x4c964f4ac38c2e1a 0xa7dc9e2fd46097c1, 0⟩,
    ⟨checkFieldLiteral 0xc4ea5334f6867bd3 0x288d221f4349d17e 0xbadcd21b4471f51f 0x887dbddbd54eca6a, checkFieldLiteral 0x288cbebe0fdf586d 0xe64b0837df98457c 0x2e5885e1a36fae90 0x3f313334de181ff9, 0⟩,
    ⟨checkFieldLiteral 0xce27e15a722244ed 0xf61d99c914c565bc 0x391b0975bc2ef9ed 0xd46641d2c8faf6c6, checkFieldLiteral 0x2f1695e820dcfac9 0x1fbd640bfb0b3ba3 0x6efa003a2c6b9e6b 0xbf429311132cc63b, 0⟩,
    ⟨checkFieldLiteral 0xdd5409524412a3f2 0xb099f85791343764 0x401afcc86b7ebff0 0xb2433cf8bea609a8, checkFieldLiteral 0x28a001de11c7924e 0xeb7056eded8b09db 0x969697050c5cf40e 0x93ee56c587d64340, 0⟩,
    ⟨checkFieldLiteral 0xe0ee0b1ecbef51e8 0xa53051218279e70b 0x06c2c9d8bb3fd3d5 0xc2266658d148a493, checkFieldLiteral 0x5dd087f46b674f0d 0xb32e64327db96e8f 0x715b94d15755335b 0x2a0bfa7766875ad4, 0⟩,
    ⟨checkFieldLiteral 0x73da67507ed64459 0x10285cc59df2b477 0xd3444ebec04fafd7 0x093cb484926d8317, checkFieldLiteral 0xed710257c6085edb 0xa3a5cb016c2874f6 0x85acb232fcaa4f70 0x22687ed2f828e605, 0⟩,
    ⟨checkFieldLiteral 0x6069aeeecec166be 0xa01d3e0198aa670e 0xc81b878e446c2dd3 0xea589c37621cbb08, checkFieldLiteral 0x3671894dd9acaf37 0x3ad25833fc0870db 0x9956f66ed6fab880 0x008aef78dcfa40fd, 0⟩,
    ⟨checkFieldLiteral 0x0122c34136e72106 0x2438bc616b7f878c 0x871f19b808538240 0xc55fd7897ebc3fc5, checkFieldLiteral 0x7e57e33afd140bc1 0xa8ad3a8b79847461 0xaa2ebf964c7197be 0xcbadeb2a2186e579, 0⟩,
    ⟨checkFieldLiteral 0x91e7ccb3fd2551e0 0xa5d65eb46e02a3d7 0xd46330cc69e8fe8d 0x5f5b45955d46f067, checkFieldLiteral 0xfd2948f98da25a38 0x23e8f50fba09807b 0x63b1df6c39281fd2 0xacb4569bb3449dc5, 0⟩,
    ⟨checkFieldLiteral 0x6c73de3fa39bfb5c 0x0e0d194a6eeaa969 0xfec992d39f3ee0ca 0xeeda84bc21419c7e, checkFieldLiteral 0xff1a0540f46e64f7 0x9c1002a6333132bb 0xb61ff85fe994dd9a 0xcfc0ead4ccc4dcdd, 0⟩⟩⟩

private def checkTable1 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0x69f79a55dffdf80c 0x43e4a781a15bcd1b 0x8c6244b5b7456388 0x8b4b5f165df3c2be, checkFieldLiteral 0xb3eff0c65fd4fd36 0xf9e336546162ee56 0xb3fbd7813ab0da04 0x4aad0a6f68d308b4, 0⟩,
    ⟨checkFieldLiteral 0xcb6115925232fcda 0xb700dbffa6c0e77b 0x6bf771c00bd548c7 0x723cbaa6e5db996d, checkFieldLiteral 0x01dc069d9eb39f5f 0x2660a06537794948 0xa921137488824d6e 0x96e867b5595cc498, 0⟩,
    ⟨checkFieldLiteral 0x847a7dc44bd38362 0x919687035cc5f07a 0xa0e9c1051f44ae3a 0x7ac6088725f5bb01, checkFieldLiteral 0x41a9f78f2b36c6ff 0x0db7b9923c4b8630 0x4f3ae817b610d952 0x8a149800fbfbc5e7, 0⟩,
    ⟨checkFieldLiteral 0x9a533eca0e7dd7fa 0x0947961237a91983 0xba5feec812c2d3b5 0xeebfa4d493bebf98, checkFieldLiteral 0xddfd4fdae1de8999 0x9ae4cdc3a711f712 0x69ee7edaf178089d 0x5d9a8ca3970ef0f2, 0⟩,
    ⟨checkFieldLiteral 0x6f663c6e756e727c 0x6ef2d89e470670e7 0x68e99ec73408f616 0x0173e3557ab47293, checkFieldLiteral 0xbd9bc4fa506e1062 0x497ed12e8035430b 0xdc6cf5c108c6fef0 0xca4815cccff76405, 0⟩,
    ⟨checkFieldLiteral 0xc34f3b625446374c 0xc9de09ee0300186a 0xfcded180dabb3df1 0xeb816052fbcbfba2, checkFieldLiteral 0x3468d091561842b7 0xc2582ee1014cc962 0x1bcb0d4063de90c2 0x759f26e2f6b07455, 0⟩,
    ⟨checkFieldLiteral 0xb5261840761361ce 0xb6f20b321a148f1c 0xbad11db52c19f593 0x156bb493b7c75387, checkFieldLiteral 0x1dc25e359c14b4f9 0x4aa3b338c1b7fe3d 0x6d4854c7597f7f9e 0x08834b640b821c04, 0⟩,
    ⟨checkFieldLiteral 0xefd7835b39a48db0 0x9f1215a29b3c03bf 0x2791d0a09b7bde45 0x100f44da696e7167, checkFieldLiteral 0x0fbd5cd62bc65a09 0xb7ff4a18ff5195ac 0x2ec8f3300c090666 0xcdd9e13192a00b77, 0⟩,
    ⟨checkFieldLiteral 0x9e87a3075f64161e 0xe28f92472e14d0c1 0x1d435c837552e5b0 0x8ed3194d0afbbd85, checkFieldLiteral 0x4e926e012c137242 0x62a159723583b99f 0x328b3a50d12ce62c 0xda6f6dafc962acd5, 0⟩,
    ⟨checkFieldLiteral 0xdd6d8eca284e11d6 0x4a479ea82cfd54a9 0xfd6919d9271ad26f 0x3aca3b5651137169, checkFieldLiteral 0x088082f6a57e8f03 0xd3237e0a9e8c5a2e 0x6c6aee9b4261a08c 0x68801807a42ac6bb, 0⟩,
    ⟨checkFieldLiteral 0x73547be5199c7ffa 0x37b262a74948aa6e 0x6a77cc7ca2b98d88 0xdc0f20741d199661, checkFieldLiteral 0xd7798c4eb7364056 0xb4fce5c49f590ac9 0xf4c090d97c81b478 0xbf6fc817ff7e65ff, 0⟩,
    ⟨checkFieldLiteral 0xbbe30e4701f01964 0x667715b62cc7638a 0x9a413e6d518b12db 0x17940b8cf6404331, checkFieldLiteral 0x3ac5e018f2cfa3f7 0xf7991c5ea8cf25e5 0xc3a1aba395e08470 0x82a64f3f8b9aaa1e, 0⟩,
    ⟨checkFieldLiteral 0xc938e80759df8112 0x198bead7f8a19dd6 0x4f10f76567c06478 0xffe58ce19e63c6f7, checkFieldLiteral 0xeea63b1baf470d0e 0xb529835e4253b061 0x781760815301d219 0x8abd03c85c526e28, 0⟩,
    ⟨checkFieldLiteral 0x0033711e66c89f4b 0xd07bf35f3c2f6f91 0x3a91d9b9f5caaa70 0xa5ece797854badc5, checkFieldLiteral 0x8f8fca78a9a5071d 0x18175bbd12b2f82d 0xb585f4ad56d4fc4c 0xc621c81729470468, 0⟩,
    ⟨checkFieldLiteral 0x3a7832b9db014daa 0xd87269420adbaa54 0x92e1c820ca306d6e 0xe5e02eac3e745724, checkFieldLiteral 0xdc95d88be8022f14 0x9a7a65dd38775178 0xce33f6c0297c4e8b 0x2ae9fb25c891ad3d, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0x2c8acde6e534fd2d 0xa77f8d4464f3b385 0x1dc9227a4a04c017 0xe1031be262c7ed1b, checkFieldLiteral 0xa44f18f29456a00d 0xf292dd419e1ced79 0x6bb6a4176597535a 0x9d7061928940405e, 0⟩,
    ⟨checkFieldLiteral 0x2b1a446b198cdb9e 0x39e118e4dff3875b 0x39cf23f7992b74af 0x0dd5d4f4cd582b6f, checkFieldLiteral 0xf388acd90f63ae43 0x6288d273fe3b56cd 0x2f5ffbdcd0e2d38e 0xe9f9bc0c3d41d5c7, 0⟩,
    ⟨checkFieldLiteral 0x501f3f770a41d4c2 0x6e9e63c1e507cfec 0x526b42ad9e2f8af1 0xfca3a3326d986c51, checkFieldLiteral 0xf1c85ea27fe1dde2 0x52abf9efa0dfd549 0xfebc85e58e18d302 0x8a9f7e0093379e66, 0⟩,
    ⟨checkFieldLiteral 0x773d40bde5755d49 0x47986f9ae9c001b9 0xb703c6f20e27a318 0x6a3d66b2c21c01b3, checkFieldLiteral 0xd7350ef0dd747181 0x8e82c82131479963 0xb43d249177894d1a 0x2ebd420a21dac947, 0⟩,
    ⟨checkFieldLiteral 0x61c488488aabb102 0x5a922b8f9c528acf 0x6ece9f92014cd2b0 0xd79b2bf188b51365, checkFieldLiteral 0xc8a766a9a2a92893 0xdc6b26b08f348e98 0x1ca21f6f31bea45a 0x25e7218800b1f46f, 0⟩,
    ⟨checkFieldLiteral 0x69a25169a1b829c0 0x0d0502b47fe664ce 0xdbe2d680bb928402 0xf802b3614bd92114, checkFieldLiteral 0xab88804175bc4f11 0x9cad194ab84834b4 0xf67b51876ccb6e17 0xa6cff736c4edb587, 0⟩,
    ⟨checkFieldLiteral 0xb59ff01db314f208 0x540e95a363d964cc 0x20c1f4d65f84283e 0x760463e95cca158e, checkFieldLiteral 0x4a5ecf50bee433b1 0x83492df912f4c8ea 0xc95156026d23664b 0xb185403f2d2682fd, 0⟩,
    ⟨checkFieldLiteral 0xec340bd1ca85dc33 0xfc8b3cd5b9cf55d6 0xa0781b2056506c1d 0xb5e2465b77e4f1e0, checkFieldLiteral 0xad748ce7b32dc3f2 0xb966fadf1fb7463c 0xb728fa46fee181ec 0x9dc5182b3ae3641d, 0⟩,
    ⟨checkFieldLiteral 0x8109af93021da907 0x207e6071c2cc22de 0x92b89bc222cf2203 0xe7aaca918859c6df, checkFieldLiteral 0x9be82bddf673ca0b 0xf312de369d347235 0x44a179f76ae4388b 0x9e15bc2d149c87de, 0⟩,
    ⟨checkFieldLiteral 0x98beeb7e2616b6b3 0x0341bec1650af747 0x60953ef4d4288166 0x5e4a524c6f6632e6, checkFieldLiteral 0x7657a1f01876a6ee 0x617ef85c070c8c6b 0x1a9a3f010de88852 0xdddc046a4dd80d31, 0⟩,
    ⟨checkFieldLiteral 0x2aa9059cfd7bfa81 0x8d0eea87b10934b7 0x60fc2d845cc80505 0x72b00b7afaa68212, checkFieldLiteral 0x56a59d0c47d8902b 0xf78fad1ce1eb4476 0xfcb4289aa1029dc6 0xaaf0d294a3cf0519, 0⟩,
    ⟨checkFieldLiteral 0x1e658d19e5a3a22f 0x195da8386fe0a067 0xceb077a0c6748e0b 0x9d64de26e259717e, checkFieldLiteral 0xfdbcb35947318f49 0x24584903e0af9479 0x29ca6a2da910a89d 0xb7406571d0aa0c9c, 0⟩,
    ⟨checkFieldLiteral 0xda9b90c05da3e066 0x2512c6bb93146c4c 0x2f253a9923ed5823 0xf312cc1bab2b0982, checkFieldLiteral 0xcd704543edbc883b 0x6d7274290f9bdd09 0x6ee2006be1855468 0xd1538fed07dde0e2, 0⟩,
    ⟨checkFieldLiteral 0x313bf878751d9fdd 0x4c3e0e33ba8097de 0x693703ed6f16164c 0xd5b0c581f124d58b, checkFieldLiteral 0xdbbb0fab1f781899 0x5f2b976dacf1ff65 0x0e26716c466c610b 0xeab80fe12ae66dc4, 0⟩,
    ⟨checkFieldLiteral 0x68270b626f79bb82 0xbfa3ba0d8d1c5a58 0x2aed8aa9d21b90ed 0x06816b9f300d716c, checkFieldLiteral 0xeff4d18929dfb1b4 0xd8ee93a6cc761e8e 0x19e3ca33d1343770 0xf0407b3f5e1b2449, 0⟩,
    ⟨checkFieldLiteral 0x02ff33b1631eec58 0xd939feb63c07fcb5 0xaee1a64281f491e4 0xb7ac73b5b8337ddc, checkFieldLiteral 0x1cb2fae30fb554cf 0xa7dd719bfbe707c7 0x51e339201b48d6c4 0x65f78afbfe8fa435, 0⟩⟩⟩

private def checkTable2 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0x2d5e688d9094696d 0x5cf8b266a41d6af5 0x0ac2839f143bd7ec 0xfeea6cae46d55b53, checkFieldLiteral 0x3155debf18090088 0x981c8957cc41442d 0xb06e4e12bf3ecd5c 0xe57c6b6c97dce1ba, 0⟩,
    ⟨checkFieldLiteral 0x33fa978bc1ec6cb1 0xfeed657d808583de 0xb367be4be6ffca3c 0xda67a91d91049cdc, checkFieldLiteral 0x7e9ea8e27a68be1d 0xdec7adc508f740a1 0x41f463f7ec9780e5 0x9bacaa35481642bc, 0⟩,
    ⟨checkFieldLiteral 0x2a65407760e5f23e 0xe2fcced65e505198 0x9d1cf6ba064caf06 0x97edc532d068e211, checkFieldLiteral 0x5c8ed23ac44cee57 0xb1b8de48c5b35aa2 0xc40a00a0606b6cb4 0xb80ee5f812eb2adf, 0⟩,
    ⟨checkFieldLiteral 0x57545ccc1a37b7c0 0xec08d0f7bb11069f 0xa6e000935ef22151 0x53904faa0b334cdd, checkFieldLiteral 0x9dcb096b022771c8 0x13999981e1443469 0x88c9eccac20d3c1c 0x5bc087d0bc80106d, 0⟩,
    ⟨checkFieldLiteral 0x6317cfc67c3e14d1 0x3402743e4fa41c0e 0x1df15a3e394aa853 0x61b0271bcc8522de, checkFieldLiteral 0x020b4b565aec0028 0xff17ac90b7cb0a9f 0x5c8e527fc47d8ded 0x876cd7d6f94c6547, 0⟩,
    ⟨checkFieldLiteral 0xd708ee342bba9ffa 0x087d87cb596839f4 0x4f8042fa91d9eb20 0xb742994cd8622ce7, checkFieldLiteral 0xe6bca245080f57eb 0x3d0feff1e977c320 0x327aa1504c5e2f60 0xa28a795048952557, 0⟩,
    ⟨checkFieldLiteral 0xff6ead7de41ccc2d 0x78f9166307930695 0xf0a8c20be67ca4af 0xa70a4d711171d385, checkFieldLiteral 0x0b594d6f8f459e69 0x3615c637207ce419 0xd6a3b494df2658c9 0x426e0ee77fed0cea, 0⟩,
    ⟨checkFieldLiteral 0xeff959f43ad86047 0x79b53a043a9b8bca 0x719cca7764ca9067 0x8e7bcd0bd35983a7, checkFieldLiteral 0xea10047e8460372a 0x79e88e2e47fd68b3 0x940310420ca95145 0x10b7770b2a3da4b3, 0⟩,
    ⟨checkFieldLiteral 0xb5a4860e78c0a8fa 0x1da1ca4647d6e10f 0x432d7e1a8302f26d 0x7e3207d4c85bcb24, checkFieldLiteral 0x2476f2f678fbf2e0 0x369f9f672386e52f 0x2c792de96b789052 0xb149052af51b3080, 0⟩,
    ⟨checkFieldLiteral 0x50e40984aa2bba93 0xeac155b49d6a1400 0x1047e54a97e140f8 0xcfbf201c40835a3e, checkFieldLiteral 0x30bb57385f8c437b 0x4505354ea90ede00 0xd8b1ec2e50967c3d 0xf5d5aaf980b22181, 0⟩,
    ⟨checkFieldLiteral 0x1a7d85b2594cca20 0x480dc5dd857ff1bc 0xe27b2956b99c4723 0x5ccbca6e4a5d8c53, checkFieldLiteral 0xfa6cc90e90356242 0x1b0479dedf9f29e8 0xd06acc55f66c2c6d 0xb5a84cf68462c212, 0⟩,
    ⟨checkFieldLiteral 0x6fc7801638524edb 0x06962cc9e90b9f1c 0xd142f384358b64bc 0xb1705f509cf75008, checkFieldLiteral 0x9eeaf9a798749488 0x01415ac7514e1e36 0xeebe953c638b3dc7 0xc1c7737b73f59f1d, 0⟩,
    ⟨checkFieldLiteral 0x63b409f94ba8cbe5 0x0fddec74d6f320d3 0xd7f48504a4a3f968 0x52636ee01595890d, checkFieldLiteral 0x09c59ccc13aa46b1 0x5225efd36c1fc2bb 0xe1399132cfa06234 0x858ea06744206598, 0⟩,
    ⟨checkFieldLiteral 0x791f41af195f3ad1 0x076c6262d922ce89 0xe9edba8836e6f852 0xbb4b0701e5714907, checkFieldLiteral 0xf1c5a7bc630e1407 0xea1bc0cab01c3699 0x91b2d6d8d8ab4ad8 0x4d9ea32b9a866bac, 0⟩,
    ⟨checkFieldLiteral 0x6f32c3619a6d7a17 0x02ced261ba0c2017 0xb34a276f9cce21c6 0xef30fafb45dccb4c, checkFieldLiteral 0x8325cc0adba463aa 0xd6246198ac269271 0x7e8d1f030d19dd95 0xd3a389020efcc244, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0x0a841e1599c43862 0x71a7f4f18397e669 0xe6d0818689b81bde 0x385eed34c1cdff21, checkFieldLiteral 0xc0458fe5542e5453 0x6b304eec2086dc8c 0x6701de19e9ebf457 0x283bebc3e8ea23f5, 0⟩,
    ⟨checkFieldLiteral 0x0bfa7945eb2a8d46 0x7294af4a110fed1a 0x18f44b620ddecf05 0xcc5ee28a5e193d3e, checkFieldLiteral 0xbee5f06014d3a0d5 0xf16348db8f21f6ce 0x8df4a9198ef636c0 0xa001242d7b71c5c6, 0⟩,
    ⟨checkFieldLiteral 0x4ceb3c1f23d2c34a 0x229ceeb7015461d8 0x2cb5da90ca2f78a4 0xd5df6715f0f1c4e0, checkFieldLiteral 0x024d0059c3226891 0x4f4dc52f7a172bcd 0x056382cdd41e74d9 0xdc288b491eebbb35, 0⟩,
    ⟨checkFieldLiteral 0xcf066415c3b92bc8 0xd51a9b4c0b5b12cd 0x29aba78f44a24c22 0xb2d839066703c07c, checkFieldLiteral 0x972c9a7d9f0aaa87 0x4842992a4b4281de 0x62f6d32ee993b8b4 0xe5ad1d0e729f9e31, 0⟩,
    ⟨checkFieldLiteral 0xeb66497ed4cc82cb 0x7a7952da092ab146 0xffc7a6e9a107bf90 0xa75feda55ec4f811, checkFieldLiteral 0x1749c69c759e2f53 0xe3253f418fe7b22e 0x8513f20ba34bf139 0xa1f1e014c9850d3f, 0⟩,
    ⟨checkFieldLiteral 0xa51e6b777a5a8121 0x84fd5cc89b89028c 0x46f7c274170383de 0x69139f4f122d8fb1, checkFieldLiteral 0xf4b6dbedaeacf5b1 0x07895b663307e9ce 0x621e924dc3d65aa3 0xad26c7d1dfbd1a6a, 0⟩,
    ⟨checkFieldLiteral 0x76e8655b049247fb 0x190d47ce58ca8fba 0x5bbb1fbace1f2272 0x8309f3f1183d0df9, checkFieldLiteral 0xb86e3b0d5599e22a 0x14f93f8e09dad784 0x22ce7bb02649064e 0x9a6fd78dd16b893d, 0⟩,
    ⟨checkFieldLiteral 0x365d5a561aa5f1f0 0x76f409b0e3e16354 0x190fa551480e82a2 0x0f2c28de985dbadb, checkFieldLiteral 0x8151eb1fda0cf385 0xcd51c9ed4a3dc023 0x4ea87c2d1b8fcaa0 0x140a2c49d2308aae, 0⟩,
    ⟨checkFieldLiteral 0xe42789743a97c807 0x5f8eeeff904610b3 0xbed085c06e896e4a 0x96b875d651a8b7ac, checkFieldLiteral 0x3702271f4648abb3 0x9662539bfcfa74e8 0xffd9830b22a349a0 0x9b9d1cfaf13a85c8, 0⟩,
    ⟨checkFieldLiteral 0xf80bff903641fc39 0xf5fbd9081d71ee26 0x9c35d0638f08fa86 0x39c629e818481eeb, checkFieldLiteral 0x0cf22a1005b1480e 0x9b2bfb259e9a9be8 0x982ea9b790bb0677 0xd0eac57c1ee28965, 0⟩,
    ⟨checkFieldLiteral 0xb950521a5096ae1a 0x26a82fff5bb134ec 0xc7d91d02a47faca9 0xe5c26e9d65805269, checkFieldLiteral 0x1d9e4d7eda5a13ab 0x0697053be64e814e 0x0c3f39bdd0b00465 0xa7f9fa4eeb266442, 0⟩,
    ⟨checkFieldLiteral 0x213a9545c0a4080a 0xc444da29c350d040 0x3157cc1b269caa8d 0x6ad5cd2fd5ad9727, checkFieldLiteral 0xf142d9c7743e2daf 0x3be9c2f91fd8a2bc 0x7b6a1a920d4e442f 0x35d3a7b832788334, 0⟩,
    ⟨checkFieldLiteral 0x6dc127b27f0613af 0x2aa8df8d5912c49e 0x0ee706d6c72ddf25 0x0946b60c472c9c60, checkFieldLiteral 0xa6ce3760636c3a46 0x71b224abf207b514 0xd5bf32d01493a917 0x8dca56fccebefc63, 0⟩,
    ⟨checkFieldLiteral 0xadc6fa8df637ed0d 0x1860fc806a282ff9 0xde0d2cdf7e6360f3 0x56512af861f4d39b, checkFieldLiteral 0x458a5e6a6f6c3493 0x4b099bf44219ac41 0x8c88cf07bd4e154b 0x42ddec49d504e821, 0⟩,
    ⟨checkFieldLiteral 0xeb0810479379f3db 0xf3382ede73ac55aa 0x58b00dc407ea05c0 0x0e8a809d8841d402, checkFieldLiteral 0x2654cf44775daa3f 0x59c9f85ea31f9d40 0x1912a09a7c2f7830 0xfae2e72df750d532, 0⟩,
    ⟨checkFieldLiteral 0xacaae6509ff8b331 0xf2a704ee5a394dc3 0x09cf57042bc59152 0x9c9486bd75dd637d, checkFieldLiteral 0xf510a68ae899ec8a 0xa0c9e5d6ee9d61c1 0xfa17bf0e8f9e9fd6 0x67268673691929c9, 0⟩⟩⟩

private def checkTable3 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0xc606ed86c3fac3a7 0x0fddf84a5947fbc9 0x637c73a4413dfa18 0x06f9d9b803ecf191, checkFieldLiteral 0xd86890603a842160 0x7ea4dd2f5c281002 0x69b8e2a30e45c4d4 0x7c80c68e603059ba, 0⟩,
    ⟨checkFieldLiteral 0x13b7e0e742d0e6bd 0xf774d163db0f5e53 0x82a2147c104d6ecb 0x3322d401243c4e25, checkFieldLiteral 0x24f3a2e96c28b2a0 0x2805f63ea2873af6 0xbfb019bc4ddaf9b7 0x56e70797e9664ef5, 0⟩,
    ⟨checkFieldLiteral 0x7532df38f191717f 0x07afb23054205ec3 0x4b362e4092882222 0x8e639ac0aa95bd11, checkFieldLiteral 0xdde088e853a1cbe9 0x8361624c1f02fa3d 0x16acc8109508379d 0x3c2f972e69b528ad, 0⟩,
    ⟨checkFieldLiteral 0x721d74d28134ab83 0x741b3f9af7643397 0x2bd1770d89665868 0x85672c7d2de0b7da, checkFieldLiteral 0xc8e3094f790313a6 0xe77f17fcc5298f44 0x6374049bfa62c2e5 0x7c481b9b5b43b2eb, 0⟩,
    ⟨checkFieldLiteral 0x00ddd17b140a1e00 0x1c47e7fb33e00c4d 0xa29b1154677bd73e 0xf9d21a485c545e82, checkFieldLiteral 0x325cda5c37101e70 0x96e0011cee87ab4a 0x200abd02cb569cf0 0x57d7ffdec4e56f8a, 0⟩,
    ⟨checkFieldLiteral 0x8d765798e27b36db 0xc9ebc1e5a9d328c4 0x33ce7a6f6a4da405 0x8f57aa39be777d9c, checkFieldLiteral 0x98732c0ab3282bc8 0x073d351c98291a38 0xfd907a9d9324888b 0x4e483d0deff9fd05, 0⟩,
    ⟨checkFieldLiteral 0x8ab3866d08bb3af3 0x36e50640b45cc17b 0xd39696e023af1124 0xb2730b03cfe9950e, checkFieldLiteral 0x8d655e547dcd62e5 0x6aa60cfd3f08887a 0xdf0c4cb27cad4ca0 0xcb1e983aece73df4, 0⟩,
    ⟨checkFieldLiteral 0xffd959af60c82a0a 0x0f9226c60f668832 0x6b06c9f1919413b1 0x0948bf809b1988a4, checkFieldLiteral 0xd4cb7f88d8c8e589 0x6d4dff08c97cd2be 0xdc6b74c5d1c3418c 0x53a562856dcb6646, 0⟩,
    ⟨checkFieldLiteral 0x1e092e05e6cb9daa 0xa357d23d069172a0 0xc24f6a1ab3a97d09 0xb3f1862e899084d3, checkFieldLiteral 0x64534b8591730606 0x01613360abe3250b 0x4ac798f225ddc96c 0xc9d27f9a32457ffa, 0⟩,
    ⟨checkFieldLiteral 0x4e335d541d9a5390 0x02eed1797e48cfd6 0xbca56e9c1ba4ee45 0x3deea68d5dfb0764, checkFieldLiteral 0x40942f2a2f782c5b 0x5c660c853ff0f8bd 0xfd99ededea9a02ed 0x9c8cd6740c15eba8, 0⟩,
    ⟨checkFieldLiteral 0x2fc909d9bac50a91 0xc943830d5b6880ed 0x6f4901fde6daa2e3 0x8f5186e184d65438, checkFieldLiteral 0xbbecfd70b56d4c08 0x1a39d1d979b5bb5c 0x7ba9ba33193acfd6 0x13e795d3d851e6c8, 0⟩,
    ⟨checkFieldLiteral 0x3202f56511a320a0 0x7c3992c2542d9d3d 0x17b173a6aed93dd3 0x4d7abe6d935172ac, checkFieldLiteral 0x5e00b57a0afa94e4 0xf7c0fdb140997d45 0x9e1326870cf689cb 0xaa361abb0854d6d2, 0⟩,
    ⟨checkFieldLiteral 0xa7488e3364af80ad 0xf5ce72b41ff9ea4f 0xc0d5f739dea94b6f 0xcf8c1228d48a7e3d, checkFieldLiteral 0x69e3053e60b1b315 0x12c8663e5ee5aebd 0x1d24faeb518b1162 0x492b14bcdc9e21cd, 0⟩,
    ⟨checkFieldLiteral 0x7a28d9568b27247e 0xb92e5c2a8013c6df 0x97e4e158fb2ff0d5 0x0fe3b29c5aeb6ebe, checkFieldLiteral 0x7674d130e324c7ee 0x19d76ab1a894c7a3 0xd652afffd6994ba4 0x06ab305adf40511b, 0⟩,
    ⟨checkFieldLiteral 0x0aec1499765f96a2 0x014f6bce8f3413d4 0x70a412240b2b872e 0xe642d928e075ce16, checkFieldLiteral 0xd5798df5304390ad 0x88bebff0166ff3e5 0x82e62f5d31870e45 0x84403e0ac67147c5, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0xccecd819f38fd8e8 0xf1b0e44dfc69752a 0x4f067ce0f02873a8 0x6260ce7f461801c3, checkFieldLiteral 0xc1a84e95b2b4ae17 0xecd292238051c198 0xa7f09049776a1ef7 0xbc2da82b6fa5b571, 0⟩,
    ⟨checkFieldLiteral 0x7ee0a1d746a51215 0x77d9d37ccf22b3b9 0xdf4f7c9373cca2d0 0x2e204ccc6a6bd960, checkFieldLiteral 0x55a2a4f60e97751c 0xb004ed3f613eebd7 0x39f7a3a130c0f43f 0x9253b2f4abb1809f, 0⟩,
    ⟨checkFieldLiteral 0x9de5c76a921420c5 0x1105b21eefba7abc 0xc20b747316b5742d 0x74bcff3b9ef76b99, checkFieldLiteral 0x9f38fdf01e18981c 0xd6518655542ac91a 0xd0843e132e68b532 0x59e3b488e2217ff4, 0⟩,
    ⟨checkFieldLiteral 0xccafc1d45c0622ae 0x00ea48a98553d900 0x0ecd4c6aa4daf0f4 0x84d9a4e7544140dc, checkFieldLiteral 0x718770a5b4240621 0x3175da9df8db60ce 0xe8ea57b36c6069b1 0x40ade4f5842c0b34, 0⟩,
    ⟨checkFieldLiteral 0x9c77eb1fc15470a8 0xb301e751aed5f614 0x5aabe8465f990b5e 0x97f7bec98b88345e, checkFieldLiteral 0x408beea71e348955 0x0197b65035126969 0x262773e250f1f086 0x2326a747b89f49a2, 0⟩,
    ⟨checkFieldLiteral 0xec2f76b4bd5312e0 0x4f02961d24e6844c 0x8df458f736cf3a6d 0x2e3d651438e89672, checkFieldLiteral 0xe8929a6ebe648893 0x2475d65d33da4557 0xa6e535e1cf0da5f7 0x37eb49423d52b203, 0⟩,
    ⟨checkFieldLiteral 0x5373026ad130df17 0xbbf8457a632e1dea 0x424d046f5db97730 0xca7031cb7fda0b5e, checkFieldLiteral 0x672e624e5006f1a3 0x30625be6d01dfbd7 0xa8fd5e63eb6997d5 0x0819517bdddfacc5, 0⟩,
    ⟨checkFieldLiteral 0x969bcf21a1b13cd0 0xef6844d539c18a6c 0x4d205537d11d7e66 0xf9c0d69ca4bc1f3a, checkFieldLiteral 0x5d2f9762934270f4 0xeeb30f822a46d9de 0xcbf066fdb0c01d43 0xb74e510200da9a04, 0⟩,
    ⟨checkFieldLiteral 0xcc630a49a589c65c 0xf4d67918b6254247 0x1fcd9c529f735e0e 0xe3f2c495ff7b5711, checkFieldLiteral 0xc841ed961a41b8d4 0xa5cb0bb97d6b6d8f 0xa5b710cbfcf16c63 0xca0de4b49670c819, 0⟩,
    ⟨checkFieldLiteral 0xfe995e08678bbafb 0xfbb9dc55479deef1 0x5da533ec3df30cf7 0x3b996cfe4d799603, checkFieldLiteral 0x94ffe17e4ffea911 0x1b1eac93a82b92c3 0xbefc0ad2930aa9b7 0xb6439d35936af6cd, 0⟩,
    ⟨checkFieldLiteral 0xe5f376c71d6fcc05 0x96ac76dc483b3f7e 0x53a7979fe0396b1a 0x252787630590a6c3, checkFieldLiteral 0x2a710e08a079c1d3 0x83184967b818c8b1 0x91db9c62f1f4b2e9 0xa96728290c579654, 0⟩,
    ⟨checkFieldLiteral 0xf3b7d539fac38bc1 0xcce0df75187f47d2 0x93e219c47b658a16 0x491927652ef8928c, checkFieldLiteral 0x8277e1b671b674b3 0x4f5778ee70eaa8ab 0xebd62d6680e8b988 0x32e05dc0278ba132, 0⟩,
    ⟨checkFieldLiteral 0xe10cff95913de936 0x8b9814d1ae10e792 0xdffce7094356b08e 0xfe5fe227a85f1a02, checkFieldLiteral 0x4454a34eebb3f1c6 0xfd8e2195c8cf31ff 0x803a282c35823451 0xe36830d1fd942679, 0⟩,
    ⟨checkFieldLiteral 0x3975f558c797f4d5 0xb6c7f1c09ec0acf1 0x86f306e1afb5d937 0xd8ae74d68454ba41, checkFieldLiteral 0x8c83925bf7d9ac73 0xbe207d1ffd260f00 0x84a870040d195360 0xb063a2fd2dee1968, 0⟩,
    ⟨checkFieldLiteral 0xdda0d943422a2e0b 0x0445f398c9bb51eb 0xabb1f9529671e987 0x499f3107380729fd, checkFieldLiteral 0x08d67b7ef116bf30 0xc7c2f5c5d2baa244 0x7675f77df719d7dc 0x538bb252c38ff52e, 0⟩,
    ⟨checkFieldLiteral 0x5a4436debdce9b49 0x16f4b8d941db6aea 0x04122e9723ffdbcb 0x488e7065627aee5b, checkFieldLiteral 0x0b23c1f24c856a6c 0xd72855ea1fc146c7 0x6c7aafd3436770d0 0xfa7e3387b7b91666, 0⟩⟩⟩

private def checkTable4 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0x2953cc8d2037fa2d 0x043ec8f575bfdc43 0x3d8348414bbf4103 0xe5037de0afc1d8d4, checkFieldLiteral 0xe0e5dc841d755bda 0xbd5f5b03ec481f10 0xf9f98d09fb990bdd 0x4571534baa94d3b5, 0⟩,
    ⟨checkFieldLiteral 0x25866a0ae4fce725 0xe7e8dbd1c6a6c5b7 0xf5ea905e8f1771b4 0xe06372b0f4a207ad, checkFieldLiteral 0xb27034f94eee31dd 0xd7484a7787104870 0x12a27bb2ad5a488c 0x7a908974bce18cfe, 0⟩,
    ⟨checkFieldLiteral 0x5e444cb4eeafc937 0xfba96a6f8616fa2d 0x1960a25bc34e22cf 0x24460c6dafd44815, checkFieldLiteral 0xc6f1aa0c393a3c59 0xa7fb5591881cd4a9 0x4a86c9b9d335bc93 0xaf12fa45580fe934, 0⟩,
    ⟨checkFieldLiteral 0x40ad6908d0559754 0x04b10bdde2a3f585 0x58d0bbf9dc0ce022 0x213c7a715cd5d453, checkFieldLiteral 0xdff2c27534b458f2 0xbb4850f5f36a7eed 0x7013ad06245ba190 0x4b6dad0b5ae46250, 0⟩,
    ⟨checkFieldLiteral 0x77f7ea6c8396bd19 0xdf7861f0fbbf6f13 0xba121c6e7fc42e6a 0xffeb1e25350d9270, checkFieldLiteral 0x979611b10213d9d8 0x19cede743ea806ff 0x90e95f36eca5e538 0x50d2e786f0e7e869, 0⟩,
    ⟨checkFieldLiteral 0xfb5d199f0556dd59 0x491c33e928f0e057 0xfca470f9ccab516a 0x5d2408aedd4c1769, checkFieldLiteral 0x65babee1f184bdc9 0x60abe233e4d5cdce 0xd29b4390298f2a91 0x3ea3f0cc3e439520, 0⟩,
    ⟨checkFieldLiteral 0x384344fe991777be 0xae6724ba1b205f41 0xa6dc47f94ce0ba29 0x6fdac5bf67d05a08, checkFieldLiteral 0x0a4abee2895a483d 0xe5c2c726ba5540f3 0xdbf542063428bac3 0xfcce01ccec763bb2, 0⟩,
    ⟨checkFieldLiteral 0xf0cc3a3b08fbd53c 0xe2838c70adc62cdd 0x8dbb9352a5419a87 0x4e7c272a7af4b34e, checkFieldLiteral 0xe0b3941817dcaae6 0x530b9614bff7dd33 0xe16fd09f6def681b 0x17749c766c9d0b18, 0⟩,
    ⟨checkFieldLiteral 0x7f51cbe81736dbc2 0x4f3442b362ea86e0 0xfa5057d6b1c513e0 0xe1dde53b5019393c, checkFieldLiteral 0xced22a015f67c9e7 0x2d570f5943e1323c 0x0e6286bc8159e182 0x8679bb16b5ea4a54, 0⟩,
    ⟨checkFieldLiteral 0xfbe6efe6337a56b3 0x41cad424ba070293 0xd5d0942b8aaaf0af 0x4d272e00dbefba92, checkFieldLiteral 0x56a26d0997e4de55 0xc58095116bd08278 0x72918843a11b7c01 0xb2cef6bd75109c43, 0⟩,
    ⟨checkFieldLiteral 0x7dbe20015f111022 0x1338049582ff523e 0x82b92c69e3e41cb0 0xf64da1d82673db3e, checkFieldLiteral 0x9fd73796154aa94b 0x3ba84c353d98f574 0xd277cd6e6e04871d 0xe5f067b903dfc81f, 0⟩,
    ⟨checkFieldLiteral 0x68c1d87c3afae775 0xc4c4946c06f9e569 0x0940b7062ab72c98 0x36075d99de8ccda6, checkFieldLiteral 0xc49bc07159733706 0xe93f8e3e1926db8f 0x71a7c4721f2049c0 0x8040c2b5670a615a, 0⟩,
    ⟨checkFieldLiteral 0x431cb4b8e781b6c9 0x8d6c2a8930bae411 0x3a0b662145fd168b 0x099aae7c800f1be1, checkFieldLiteral 0xdc0329d7ea2de7d4 0x4ae5dfb590655987 0x64bf97be0b22643c 0x8afcbce5c7cb1077, 0⟩,
    ⟨checkFieldLiteral 0xa57e4d1987f374d9 0xa180cc07583c0562 0x581d67cf2b082c84 0xa0972cefddb4f4d8, checkFieldLiteral 0x69d55124092f034d 0x46e4ca541dda8c64 0x3353c16501a4c8cb 0x3226fbe09af2aa59, 0⟩,
    ⟨checkFieldLiteral 0x3a2a0ab600489cc4 0xec5782e9d3ab597c 0x1756c74fef8d569d 0x67f97d48cdba510c, checkFieldLiteral 0xcfd11dff7e4f7414 0xc4046c42fdc6f4e3 0x0869963607c27e7e 0xb75465a0ad4352cc, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0x32427e2840fb27b6 0xc76e3db2be430576 0x10f238ad61686aa5 0xfea74e3dbe778b1b, checkFieldLiteral 0x701d3db7f23cb96f 0x126b596b973f7b77 0x7cf674deccb6af93 0x6e0568db9b0b1329, 0⟩,
    ⟨checkFieldLiteral 0x7c58213c0157881b 0x679e257fbccc4ec7 0x02ad1091cf3e8b9a 0x8131a36f9980cb2f, checkFieldLiteral 0x7432ab46a606e7f9 0x6af59f59c1bfa97d 0xd88ca7becb10d4a4 0xc3686f510ce78a4d, 0⟩,
    ⟨checkFieldLiteral 0xa36a69fcf3c6e5b3 0x53fdce243506f8b5 0xf5b822e49d5babc3 0xa3bd65c2ae1bf3b3, checkFieldLiteral 0xc85c1a1bee730189 0xaf923151d9944b2a 0xb0421a901de478f9 0x7d4809cb0ad7310d, 0⟩,
    ⟨checkFieldLiteral 0x782c2e8c65f72253 0x5edf77f2b857953a 0xf260c8a254e09b4b 0x9a457a04a3e24f78, checkFieldLiteral 0x39aed2186f5839ae 0xc782c9e77f5f2be0 0x7490bf57c574f2bc 0xb105920158d1117b, 0⟩,
    ⟨checkFieldLiteral 0xc819ca6ddc1303a9 0xa879e8f7db043d4c 0xb41af9a3ef323178 0xa72b70cdb39a2724, checkFieldLiteral 0xe2fe6fd83a8474a9 0x8dc364efd024ea78 0x9566637589cf7101 0x6bfead30371b6d4c, 0⟩,
    ⟨checkFieldLiteral 0x69daab8f0e99b4dc 0x766255cb33153533 0x704fe0c90c489112 0xa86e3fd9b45a9f7f, checkFieldLiteral 0x134c68ce733f9b60 0x8523ddd2b88a7004 0x17b48a7c9ad9a0b0 0x66bcb83ceed43f1f, 0⟩,
    ⟨checkFieldLiteral 0x04b5a4024c1d6a60 0x070665fa7a4fb860 0x73e7ba3b6e8fde02 0x9962a52ede8f3774, checkFieldLiteral 0x62317601aa273814 0x7dbc5f42f613997b 0x55f931aaba024ff4 0x766f816d232a1602, 0⟩,
    ⟨checkFieldLiteral 0x69a16b7efe5712bf 0x66a604a9ced28f4d 0xe2e21d2ce190ad6c 0xd8ee067fcc12132c, checkFieldLiteral 0x27275d15f3c61e6a 0xaa90429b60eafcf9 0x01b4a10cf7a029f4 0xcff884b8c36ab828, 0⟩,
    ⟨checkFieldLiteral 0x30761769a96adc48 0x4371a6176e2cd530 0x7ad4fdd74aa1ca4c 0x0ce7b8ff818b6f92, checkFieldLiteral 0xd6da968f15b90456 0x150a3bbd1e606c16 0xbfffd5fbfa6a81a5 0xaec7353eba783515, 0⟩,
    ⟨checkFieldLiteral 0xc93a14d89cd6b4e0 0x933be3f87509b30b 0xdee845b0f1014b91 0x66d11c27c8e4f15d, checkFieldLiteral 0xa36f9b132f89ddfc 0x4255d438b6c6fb38 0x51633614e1013876 0x0fd9ecde66dfa661, 0⟩,
    ⟨checkFieldLiteral 0xcb781e10fd015628 0x5580e5502bec2fc6 0xb1a7db709bae6df3 0x47a044bbe121c001, checkFieldLiteral 0xc57661c5d391436b 0x7f3b67787b92632e 0xc84693d999752cb7 0xdb070204c6eb617f, 0⟩,
    ⟨checkFieldLiteral 0x6d5ebc0d57d21b7a 0x2918c0c110e8dd02 0xbf5cf6a80bfb2d9a 0xb6341e3f6bef8af9, checkFieldLiteral 0x7b12147a53a32366 0x9112bc013c9895e7 0x3fcd06754885d5b2 0xb7d2dfd023a8b25a, 0⟩,
    ⟨checkFieldLiteral 0x08c8324eaeb2bab3 0xf7ef3960c58d82d8 0xcf993953588bb32d 0x29787340deaf837b, checkFieldLiteral 0x7ba08216fd18b3cf 0x4ae92a359c189ad7 0x9adf99246709d9cc 0x1a0b92132df13925, 0⟩,
    ⟨checkFieldLiteral 0x664480d6d8998900 0xbfda480df1d15ea6 0x0d9bdb425832946b 0x1537db03d8ec1ab4, checkFieldLiteral 0x2f58d313f77b112b 0x20c339b4732be6d2 0x39c4dda09d6be338 0x5f04e5d07e133f91, 0⟩,
    ⟨checkFieldLiteral 0x98bdab7dc518e5c1 0x2f86f5c7a02f28a1 0x43911a34f05ad8c6 0xfb44effba70d8d2d, checkFieldLiteral 0xc5278dd2d210af69 0xfd22f1f6b63397c7 0x9719daf074e5ba76 0xc2f4426e1d64ec47, 0⟩,
    ⟨checkFieldLiteral 0xb3633d71609c256b 0x90bc529b5273aecf 0xd33e0f735421df06 0x033372d14587514b, checkFieldLiteral 0x89902b8ffe0101f5 0x0282bde587753cc7 0x8688aae89b0a7a06 0x22144c5692a80689, 0⟩⟩⟩

private def checkTable5 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0x52c02a4417bdde39 0x1544e179b7604329 0x10a2570d599968d3 0x76e64113f677cf0e, checkFieldLiteral 0xb4b1752d1901ac01 0x5e2a33d2b56d2032 0x577066d70681f0d3 0xc90ddf8dee4e95cf, 0⟩,
    ⟨checkFieldLiteral 0x3ab150242bcbb891 0x8f7cc643df26cbee 0xe8281baa743f8f9a 0xc738c56b03b2abe1, checkFieldLiteral 0x17e735d9699a84c3 0x82314eef7880cfe9 0x7f718f2eacbfbbbb 0x893fb578951ad253, 0⟩,
    ⟨checkFieldLiteral 0x06ec36885b3772d7 0xf4b932f8ac866dce 0x6bf0e7d74d743353 0x7de69bc7c01900a8, checkFieldLiteral 0x7145f46d7768b096 0x17751425e0156611 0x67501c1400441e94 0x6d79e716a068d757, 0⟩,
    ⟨checkFieldLiteral 0x372e9f6588f6c14b 0xd1d72e5f3a925014 0xe264c7637c972877 0xd895626548b65b81, checkFieldLiteral 0x79363ed75d7d991f 0x03428d632bb067e1 0x728ec60818c340eb 0xfebfaa38f2bc7eae, 0⟩,
    ⟨checkFieldLiteral 0x76b4468cad06d481 0xec97c8e98599af1c 0x485a202c6b34a221 0xc187b7f42508d703, checkFieldLiteral 0x5ba88bdd0b39466e 0xe7defc550a603e55 0xe1d1cca6aec436f6 0x7de6ad55a1123634, 0⟩,
    ⟨checkFieldLiteral 0xfb29e1a2f0b76008 0x83df58fb16d98416 0x58ea93522f118ae0 0x43e4fa2b0700284d, checkFieldLiteral 0x55652ce1307f85e9 0x58e2467a5f0510dc 0xcab4520cc3001893 0x521005149591e4b5, 0⟩,
    ⟨checkFieldLiteral 0xa3bcad9ab3dade4c 0x72fa60a8a3c8d585 0x5cbcf23bfa3ad3f1 0x3d2c5551a9530f71, checkFieldLiteral 0x912acc4973234ec1 0xf9e39ccd6ec74444 0x51ae59aad1e9b1d0 0x2e1e6b7885ee7800, 0⟩,
    ⟨checkFieldLiteral 0x49150a564f676e03 0xceffc73693e84edd 0xeb0f6433571e8761 0xb8da94032a957518, checkFieldLiteral 0x1488e4e74efdf6e7 0x92cc584d95ff3b51 0xd7c99cc9762808b0 0x2804dfa44805a1e4, 0⟩,
    ⟨checkFieldLiteral 0xa544ea301e54bc5f 0x3ece5730d8c91ee9 0xaf406d627a471a9e 0x8b46a47a1c5cd44d, checkFieldLiteral 0x10f28711af36773d 0x7ffc2e07b9a4f204 0x5f8d6250445d69e1 0x25b3003fd1d60d26, 0⟩,
    ⟨checkFieldLiteral 0x182d2497576975b1 0xaefb39398246ac66 0xe5fda3eb3db63188 0x1b018e8de42a5547, checkFieldLiteral 0x9dde615e73c1cd2b 0xa19f17c391e148b3 0xb26c3a877bd0503f 0x0ea481b4daaef021, 0⟩,
    ⟨checkFieldLiteral 0xe35f3574b1a67542 0xc38429b578c0cb7e 0xbe25914bce994237 0xee5e6a0c2017311b, checkFieldLiteral 0x2a8f04a40ac45c7e 0x21861c31cb6190d2 0xa29047754f1d48cf 0x2c05afc33f5dea6b, 0⟩,
    ⟨checkFieldLiteral 0xb2a74d1413a73681 0x86822ab0b9f151ac 0xfa11ca446febdb05 0xc75d67677bff57fd, checkFieldLiteral 0x14def3395cd419aa 0x8082f88a29f9b44d 0x164c7322561ff1df 0x5757e1f09343289c, 0⟩,
    ⟨checkFieldLiteral 0xfd6d5e910f803f2e 0xd5aaa05ac48f8eb5 0x69ae230b22d0a417 0xab6f9e09a7c4b425, checkFieldLiteral 0x880be5c5abfd6329 0x3e31d040ef60f9cc 0x91737d2ee61d3de0 0xa78f468a87c19ece, 0⟩,
    ⟨checkFieldLiteral 0x5efd5917e5bc0a0b 0x1103cf81e680831e 0xb652b7ad024faee2 0xcc56861e6b26f03a, checkFieldLiteral 0xe99775b4d610cf9c 0x0e0913714f53d7a2 0x664bc2e6a7cbe13f 0xa1294aac62d728e0, 0⟩,
    ⟨checkFieldLiteral 0x7cb09e731c2f9715 0xeaab6a73b5bed928 0x9044c3bbf4a160eb 0x92a08fedc238e98c, checkFieldLiteral 0x7a22dff80922943d 0xe8f98151b7473a79 0xcf612bb6f96c52c8 0xc74c90cf9e638015, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0xf1a11778e3c0df5d 0x2019effb5156a792 0x7d8adab9475d7fab 0xe80fea14441fb33a, checkFieldLiteral 0xfcb4291b6ac9ec78 0x2d155e80af322ea9 0x1e89768ca3ca9447 0xeed1de7f638e0077, 0⟩,
    ⟨checkFieldLiteral 0xc79b264a71452290 0x14063f9cd33b5adb 0x6aaff5154c03406a 0xed3d5356564a34c5, checkFieldLiteral 0x0e71458a4eecceb6 0x1cdee9d18d7300e1 0x86d0f71eac480657 0x411b237627e634d5, 0⟩,
    ⟨checkFieldLiteral 0x34ecbc98149a96fa 0xa0903553163f2919 0xe3f3fb2c0dca26e7 0x579c818be65d7636, checkFieldLiteral 0x0a8e14650fcbe208 0x9ce1a2c4986697ad 0x06953a17b5a11c23 0x99d9a8ca3fa91540, 0⟩,
    ⟨checkFieldLiteral 0x3c690f0b010324ed 0x745217f95568ccd6 0x4359dfa32b0b561b 0x0574eb1311db42ab, checkFieldLiteral 0x754cc8dd8f7893e5 0x50767f9415080b52 0xec686be2a0e0a461 0x6ec7c9b46c0c46ae, 0⟩,
    ⟨checkFieldLiteral 0x7434eaeb2c9b5fec 0x661746613bcbb22a 0xb59fdd98787744fc 0xde2e7146ae6c81f5, checkFieldLiteral 0xd29296848fa9a926 0x93146383b5b67c4d 0xbeb1abaa55c841da 0x8d34747b0e67eace, 0⟩,
    ⟨checkFieldLiteral 0x67ed7a3d578a4b39 0xe3eb87f6d2a71961 0x170ce7dc31e2347c 0x3eadfca155de7c85, checkFieldLiteral 0x093c05b7bde26fa3 0xe70dbfeb46e895f9 0x183037a82ec720d4 0xdf2938f3644d958a, 0⟩,
    ⟨checkFieldLiteral 0xc194d4cdc2acb595 0x0a9df43a15fd910a 0x7b9256d5d16843de 0xc5a488f0b0e35ee7, checkFieldLiteral 0xd0aba0cd5d9de3c7 0xd64d5671aa1d3e6c 0xe45802f7054ef36e 0xbe7ec80f6e849eca, 0⟩,
    ⟨checkFieldLiteral 0x46392022e42b9ec2 0xc06ac4821d1b68fc 0xa2a22fcd364ae327 0xaa276e9d807955a8, checkFieldLiteral 0x07e2ed3d79fd8886 0xd90e36ac983de99c 0x4dfc457b4f6caae0 0x46aad3170e54eab0, 0⟩,
    ⟨checkFieldLiteral 0x64f9a8a1797435ca 0xfccc2acd11c7bc49 0xd345d16265aeb615 0x1e12857128aa3c37, checkFieldLiteral 0x1ae3cb0af04cc563 0xfa80970856878558 0x581108b99e6a8e28 0x2f9cc5678e60e2a9, 0⟩,
    ⟨checkFieldLiteral 0xe0a4968b3ded898f 0x14168e0fadee3431 0x067ed8eea05be284 0x578637b615090914, checkFieldLiteral 0xa0ac3c09fc47071a 0x89a7a6b7cec7f6c4 0x3d16f9052038f065 0x428c1d0bbcb8764f, 0⟩,
    ⟨checkFieldLiteral 0xfb2102110c664d9d 0x23f7cd4b1072a045 0x12dd105395c60ac1 0x7704648a32a279b6, checkFieldLiteral 0x406c1d347bdb427a 0x9632311fe69a2f4b 0x351c30fc2f375f5e 0xe6a2bbe0bdc39ffc, 0⟩,
    ⟨checkFieldLiteral 0x2bb8542e5b8e6a42 0xb4b6d5652a6835af 0x2c88d3ab18cf1b87 0xb819fea2969fb5cc, checkFieldLiteral 0x6ff020cb940ab7ce 0x353f5d9ac655601c 0xd9c0c6b017aa1505 0x1aa8caab92b13e91, 0⟩,
    ⟨checkFieldLiteral 0xdaf9598b2a8a86ce 0x3eb697c39bc3f39f 0xe4ae16aac79fc7da 0xfd571a6c02e873ed, checkFieldLiteral 0x925ba5fa28970fcd 0x87e158794b71e857 0xa6c7feb312012329 0x8fc79ec68ccd9c89, 0⟩,
    ⟨checkFieldLiteral 0x561ceba0bdb504b3 0x29a8a1ba97d8a09b 0x7ce7dc32561e037c 0x13c37df43e301abd, checkFieldLiteral 0x70a1b7c41aee5a44 0x36072e878baa7e18 0x823d550da7025160 0x64051224d0b58edd, 0⟩,
    ⟨checkFieldLiteral 0x8eacf7701706afe7 0x4e16e8394f42736d 0x30afacde8cb66740 0x958b162a6d3d9676, checkFieldLiteral 0xb1074cc68e353b81 0x29877eb73a25dbdb 0xe8aaa738366cb677 0xbda6cb2b4b7fa456, 0⟩,
    ⟨checkFieldLiteral 0xc18baca1f267f6be 0x48c7237f08b0b2c0 0x43c83291d78dd5e2 0xf2e6606e9b6cd0e2, checkFieldLiteral 0xfad975f03d5c6105 0x8f5828b932050019 0x044c7e851ee33829 0x10c7a9b31fee7f43, 0⟩⟩⟩

private def checkTable6 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0xddc07bbcc4e16070 0xf2a182031efd6915 0x13ba48e51d567543 0xa301697bdfcd7043, checkFieldLiteral 0x0c0d1a041e177ea1 0x1735dbf7c0a11a13 0x081809fa25d40f9b 0x7370f91cfb67e4f5, 0⟩,
    ⟨checkFieldLiteral 0xab7ac63e3fb04ed4 0x08cc330b11307fff 0x463f9d0512678de2 0x90ad85b389d6b936, checkFieldLiteral 0x991d4d48cb6ef150 0x39aefabe1582894d 0xaffdcbd9427222b8 0x0e507a3620a38261, 0⟩,
    ⟨checkFieldLiteral 0xaaf47ec415d5e807 0xe0b2d636aa3c1a2b 0x70511e94cb138de2 0x4f383151c320f36c, checkFieldLiteral 0xc7f87d637777c17d 0x68d55d9476b93d2f 0x50f0bafa7d37af44 0x4399de3703a9896e, 0⟩,
    ⟨checkFieldLiteral 0x1b7b444c9ec4c0da 0xe88c5678723ea335 0x9239c1ad981f162e 0x8f68b9d2f63b5f33, checkFieldLiteral 0xf23cbf79501fff82 0xbbea2cfe95510bfd 0xde1d90c2b6be215d 0x662a9f2dba063986, 0⟩,
    ⟨checkFieldLiteral 0x3d26e9ece9615d11 0x474e8cacf35b89d6 0x14185a2f965174d5 0x16914b203c1de32c, checkFieldLiteral 0x9b6c7bdffb13480e 0xa10d58abe8325d6a 0x2b0dffda23ef110f 0x411c1e7e87bf14d3, 0⟩,
    ⟨checkFieldLiteral 0x8d7fd8afc251b6ca 0xb33e2ab1ee69a4f6 0xbc37cb38f57803dc 0x79d2bbc428ec06da, checkFieldLiteral 0x522912581cb07f44 0xa8d5ca6a9a4b771d 0xca133672d1475054 0xf564baba64a5dc81, 0⟩,
    ⟨checkFieldLiteral 0xd647e2754587faa3 0x7d160fb55b53819b 0x4f70572e006fa9f7 0xf9568016e891fedd, checkFieldLiteral 0xefc7579ea60e169a 0x2c3fa188a171f5bd 0x236b1e47519c842b 0xffb7ba253e805429, 0⟩,
    ⟨checkFieldLiteral 0x6686fd5053231e11 0x1f48e86503681e3e 0x5ff99ff9198c3609 0xe4f3fb0176af85d6, checkFieldLiteral 0x822c38576feb73bc 0x6cc7e74ec951d1c9 0x1661a6d0ea02b728 0x1e63633ad0ef4f1c, 0⟩,
    ⟨checkFieldLiteral 0xba812ed71e8d383d 0xe7282478ea9e7b38 0x3597cf0708335a20 0xa6006e60efcb9f60, checkFieldLiteral 0x1719dd40bc870875 0x4925b8a4d3c73092 0xf631579ae6488f43 0x963393965ad00829, 0⟩,
    ⟨checkFieldLiteral 0xbd698131ea92b8c6 0x141012cc8365e4cb 0x8a9a6833bf011caf 0x986173e48a02f0ff, checkFieldLiteral 0x8b78e55d5510c67b 0x87a6b6de6b5d7a78 0x3e3c3ad0d2d42185 0xc863e30a0de5768f, 0⟩,
    ⟨checkFieldLiteral 0x22ade3dc33048d5e 0xf859a1586f6a7e19 0xb8402c712bc52594 0x11e3347940be2806, checkFieldLiteral 0xbcf4822fd955fa11 0x58c292fea49d0eeb 0x72ecaa85b8671ef5 0x8726f5806156b874, 0⟩,
    ⟨checkFieldLiteral 0x501fb3a455ccf6b0 0x3d633daea2d45341 0xf2d8878e3ded87cc 0xde2b5ce9dbce511c, checkFieldLiteral 0x34829eb711100666 0x65b8c45ac66318bb 0xbbf717e98b1a3744 0xf10576f3d3c3e0e1, 0⟩,
    ⟨checkFieldLiteral 0x76fe2863c2a0bd71 0xd40cdf25bf6fec39 0xd2bb95543aadbca1 0x6628ef32f8b18622, checkFieldLiteral 0x114ba050dc1cfaef 0x05be1ac9b9dee50b 0x08336bf6fccdc7cb 0x934f614a68908e1b, 0⟩,
    ⟨checkFieldLiteral 0xeb66552a117d88c6 0x6f24818331dcf134 0x27cd3562d83a9711 0x12349745dfd8f6ec, checkFieldLiteral 0xa47bf3ce4f0832ef 0xaf06b5c3281238c2 0x0993fcbe7ce378c1 0xc7c11ab445218888, 0⟩,
    ⟨checkFieldLiteral 0x8218b3e3780fd938 0x4dfb6814b67e2941 0xad1ffe73776bd4c3 0x7733e7a6624c8b56, checkFieldLiteral 0x0265bb5b7279a829 0x4b5863b26f5c4d9e 0x7273694823fcccb2 0x9218b7bca3242c34, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0x16fb6eae20eae29e 0xc7034f2f0d4e1d07 0xeb961537a45a4266 0x8c00fa9b18ebf331, checkFieldLiteral 0xe7d2a4c66702414b 0xc2fadafa81e36c54 0xa9dc343a3736c974 0xefa47267fea521a1, 0⟩,
    ⟨checkFieldLiteral 0xff4be117f1af7486 0x3552b2eea5bf40b3 0x836cc54b474890c8 0x16269135efd48fac, checkFieldLiteral 0x7261b512e0f0be49 0xf3159934892a547d 0xe773236c6bcf5438 0x5926f0a0793f7122, 0⟩,
    ⟨checkFieldLiteral 0xebac02dffbd9f22e 0x90110363123b5995 0xf3b69a983e4d0c49 0x3690b17801045640, checkFieldLiteral 0xc213725ba60b22d4 0xbc32cf1828f488ad 0x8539d33e2e98d2a8 0xd653543d36da061d, 0⟩,
    ⟨checkFieldLiteral 0xfe61cc423a74ae62 0x80f8fc89f5440618 0x07d33a1c16a05495 0x28e4bf3699443eac, checkFieldLiteral 0x58879027da40bd6b 0xea082530ab3bebdf 0x83d079116c7e8994 0xa411e37ce88e7ace, 0⟩,
    ⟨checkFieldLiteral 0xf20e6d5284c9a6cb 0xd6f8f82138e151a5 0x0e07d081daec2cfa 0xb5af4299bcdacef1, checkFieldLiteral 0x43b2479bab95448d 0xc8cf65fd0aedcb20 0xf572987eb137dc09 0xc09844078a7db82d, 0⟩,
    ⟨checkFieldLiteral 0x8294d7a244a3ad5e 0x76b4931025a7117c 0xc2ce1a748d5bbd75 0xd2c3cbd0b2c58575, checkFieldLiteral 0xf4f42a9e28c21b44 0x06bad48ac9ea663d 0x600da973f6aa6fd5 0x0dd9f424ca9856ff, 0⟩,
    ⟨checkFieldLiteral 0xd23514623289dcd6 0x13d7ae8e0cd6bdfb 0xf105c782343f6369 0x2c1e4fa7c5ebc224, checkFieldLiteral 0xa0c95889f7bd05e6 0x18d4f4156e94b1bb 0x9747aa9de349929f 0xdec217fdff3b4dec, 0⟩,
    ⟨checkFieldLiteral 0xcde89c29255cf594 0x12ab2e268f78efd6 0xcf8e12e106a09413 0xad9e2527e735ead9, checkFieldLiteral 0x02783bc47db525cd 0x2af109121e7d6c83 0xfd2cb1b3f80f7f11 0xf77847106c82c672, 0⟩,
    ⟨checkFieldLiteral 0x9887952ad1d51e73 0x0b2294446de267e6 0xbecf151bf0f894f2 0x36cba7bde6a66e27, checkFieldLiteral 0xf337048944b69d08 0xa6d936811f58bdff 0xa57ffef71ff97e60 0x0a7b34f43cbd500b, 0⟩,
    ⟨checkFieldLiteral 0xa6e9d7eff6e74dd5 0x196df9f69c933251 0xd008869714dcb2e7 0xf4740df9b3999c3e, checkFieldLiteral 0x3e3d8d95f2cf2e68 0x3a62228529f27863 0x6802d08fe1ab5d61 0xc0826eb5dc1f4de5, 0⟩,
    ⟨checkFieldLiteral 0x55f9cec76c970e96 0xb7d5d58b5133a429 0x32fe0b2faf5845c1 0x78291b9c7464a929, checkFieldLiteral 0xff2456c635089fc3 0x9837135752bdaebc 0xb9be09d0a199965b 0x1e5682d4db976c9f, 0⟩,
    ⟨checkFieldLiteral 0x730a5bc8be5e0000 0xe7a50b761a766a38 0xa317ef36e945e1c5 0xb0736b78ce4b4caf, checkFieldLiteral 0x8ba7ac502aaa8cc7 0x3aaa7ea31d789aca 0x6870e6fb24ea127b 0xbfb82630c4dc5c1c, 0⟩,
    ⟨checkFieldLiteral 0x1189e10637dd21bb 0xb66051b1874b0c32 0xf46ecf6fc5eb2af4 0x3b75bfbe8e372311, checkFieldLiteral 0xea50aa295a879908 0x2e42a095d7d1bc2a 0x4595e24887940b4e 0xb9144a33e3c3339a, 0⟩,
    ⟨checkFieldLiteral 0xd0ff819292dc0221 0x29a6a835a65002ff 0xaeadf79e5587f6c0 0xc6e03d58bf948b12, checkFieldLiteral 0xf0e6d3cee80fa0e2 0x1eff15c5843db1c2 0x217861cc1fc76629 0xd70a618cb0dfcd27, 0⟩,
    ⟨checkFieldLiteral 0xdfdee2219d245f11 0x8007eee7f53e3431 0x87453f680e3dc23f 0x25c99c6f0fc1d22f, checkFieldLiteral 0xb2b95b3261ad3372 0xb175e879bb2f1db8 0xff5e9a77064bff61 0x74259e360f53f6ff, 0⟩,
    ⟨checkFieldLiteral 0xd9c82922decc5243 0x12e28f2b722adeec 0x9477c1e72d6fb219 0x19f3e449759084ab, checkFieldLiteral 0xab66907da497f3de 0xf41480faadfaf76a 0xbff245ca1c1748bd 0x5100a18f89d21138, 0⟩⟩⟩

private def checkTable7 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0x997fddfc60cb3e41 0x143d084f308b92c0 0x3e10cec0a9e98ed3 0xe7a26ce69dd4829f, checkFieldLiteral 0x0e8a9421cf2cfd51 0xd0a6b2c0420e83e2 0x471b006a1aafbb18 0x2a758e300fa7984b, 0⟩,
    ⟨checkFieldLiteral 0x3cf29eb3de6b80ef 0x71cbcb967d79424f 0xd23540c223bcbdc5 0xb6459e0ee3662ec8, checkFieldLiteral 0xf30bf0b61a71ba45 0xc4b3ae6d48e35b2f 0xe1dadf16e5661db3 0x067c876d06f3e06d, 0⟩,
    ⟨checkFieldLiteral 0x94427be5daad8fc5 0xda2390e6161c8c26 0xf614cadc01922be5 0x2aaf256ce9d02d43, checkFieldLiteral 0xc6f33c4bf403ba3e 0x168ecf48ccb28062 0xb6cdfb3e1a629e2b 0xbb5be9ca10d57d34, 0⟩,
    ⟨checkFieldLiteral 0xdeda0f5b496943e8 0x1d6f1fc67e73c5a5 0x793234aa118f0623 0xd68a80c8280bb840, checkFieldLiteral 0x294c84266b133120 0x5b0e7b8f7845295a 0x0c4b1f9177b0e28b 0xdb8ba9fff4b586d0, 0⟩,
    ⟨checkFieldLiteral 0x964551de4aa9a7e2 0x7a6b0233ce2d4fb9 0x3e0ecec39f274900 0xf79ff2c3a790a2ec, checkFieldLiteral 0x2ee50a62433dd0b6 0x9c9e00b49e06551e 0x1dc7e3a3d9a01f2d 0xc0e4cea8716fc863, 0⟩,
    ⟨checkFieldLiteral 0xd851fcb879d04778 0xddba83ff91774d53 0xb6ca1328ed5e99e5 0x465cc2a9271be8d4, checkFieldLiteral 0xe656410d7175d87f 0x5fb59a417a31862e 0x1e4193e27b6577fe 0x7bc90bd876c23f0c, 0⟩,
    ⟨checkFieldLiteral 0xf6b8790e67c42dcf 0xd8fda032f4a3be11 0x6efd8856385638b2 0xd5adfc31c5e62a20, checkFieldLiteral 0x8f13257f2fb404ab 0x8295b4bb50658196 0x4f5664da52119ddb 0x1ae09791ceec9cfa, 0⟩,
    ⟨checkFieldLiteral 0x4095980fc28d3d5d 0x9612aeb973449cea 0x52dc0270907a30b0 0x324aed7df65c8042, checkFieldLiteral 0x967224af96ab7c84 0x19213b0c7e332843 0xf130c0c35aec1f4f 0x648a365774b61f2f, 0⟩,
    ⟨checkFieldLiteral 0xc1f43db1839a05ce 0x659bfcf7762ab3c8 0xb0764b52244b5f8f 0x46067e850e9b99c5, checkFieldLiteral 0xa2553e19dfd5fa22 0x9111159b544c5b67 0x70b58fbc2742463f 0x6c672746522839f2, 0⟩,
    ⟨checkFieldLiteral 0xc2fb7cb281118c5f 0xc8a39f5987cad164 0x097b45f70dc7c596 0x8d23cc62e4e61c49, checkFieldLiteral 0xb8bec45e8348b76c 0x7eb70d496b9d0a50 0x50c86c5e2e352597 0xa3ea06e68e31530b, 0⟩,
    ⟨checkFieldLiteral 0x185e3ca4d69b5c4e 0x1ec75c564fa8cc82 0xe2335d76068cb72b 0xa6f83e6f8780ffe1, checkFieldLiteral 0x3f7850651bb24f9d 0x1844669ff2cfd92d 0xdd2766e83a37e251 0xd2e06dc4a9a742e4, 0⟩,
    ⟨checkFieldLiteral 0x20555863acde4950 0x9dba73a10508783a 0x2efd775a95c598f6 0x32c69c9c2cdf7023, checkFieldLiteral 0x3a12e76bdefd8a66 0xa084c666c85084fe 0xa5384c0de84657f8 0xffa539bb298b514d, 0⟩,
    ⟨checkFieldLiteral 0x8960bcbaab6c808c 0x17e619e270106248 0xab69bd0030f8714f 0x27a1b745a86989ac, checkFieldLiteral 0x3f5868e03cace7cc 0x1276918a5e7cefc5 0x0a5e683858be66a7 0xf9894b63e86ddfd9, 0⟩,
    ⟨checkFieldLiteral 0xfdbb09aaf28e6852 0x2498dfb76c0934ae 0x3f8f4ee395f59301 0x47585e4d0f202266, checkFieldLiteral 0xb8c8e281e91bd1ca 0x884876e96bf3a4bf 0xafdf466f67698c06 0x8d88c14c47da933a, 0⟩,
    ⟨checkFieldLiteral 0x122c202345055f31 0x46aaf808633ae5f3 0xb807479df776606a 0xb8d0c5f95da6b10e, checkFieldLiteral 0xcd4f71fb42a55a50 0x93bbef218bc74999 0x0752e1c61c3d5194 0x81524e7b5b61db2c, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0x8e8bd373fd054c96 0xeec4143ba8d1ca88 0x6d51dfdbe5fee5dc 0x4df9c14919cde61f, checkFieldLiteral 0x92ebac06cad10d5d 0xb5d506cdc2884901 0x050974c23a1d85d4 0x0035ec51092d8728, 0⟩,
    ⟨checkFieldLiteral 0x51cae5a33e6191d6 0x520720795ba0fcf0 0xbbcb3d167466835c 0x9d953172e02d9428, checkFieldLiteral 0x330d8b0d2f8c7002 0x30665fc7830c4bd0 0x4e535e1d93b53ec6 0x40e22d3011a8d317, 0⟩,
    ⟨checkFieldLiteral 0x7ff91b0c2975d555 0x96cc92832f39f34a 0x8ca9c1984f4ccd17 0xa71f2c4b2363d4d9, checkFieldLiteral 0x36ae86148a39620f 0x128e3fade1485409 0x5d14267826805ee4 0xf0c7d1a1c2a1f3af, 0⟩,
    ⟨checkFieldLiteral 0x93130f66dde4d4c2 0x0560433c7d1e3b9e 0x41c79cac713a8004 0x5eae256b17421a74, checkFieldLiteral 0xed1db6064d55a9fe 0x588f41120ae580f6 0xbf04e05df4b4369b 0xd25bec47049a1b74, 0⟩,
    ⟨checkFieldLiteral 0x0debe763b5d8b7d5 0x8ac4e94b1d9fb0cb 0x212458bf11958c49 0x1c558e1d75ab7ad9, checkFieldLiteral 0xd0aa1ba4b5d6851d 0x96f1074e5e390c72 0x1f0d157779d26651 0x70bf999f6ebfa2d0, 0⟩,
    ⟨checkFieldLiteral 0x0a298228a37a5a73 0x93688c1027de336c 0x2ce33bc12f1580a1 0xe2ef67c016014859, checkFieldLiteral 0x88116c67d40ec408 0x8ba886f7f774c4a3 0x50438820cd1fcb6d 0x7fbe22a5649a1eeb, 0⟩,
    ⟨checkFieldLiteral 0xfa757ea1e2c738bd 0xdb53e122cc849cdb 0x995d70f3b98f471d 0x5c34fbb0cbe224c0, checkFieldLiteral 0x3c73e9f66070d140 0x909da55548b3d13d 0x022cb2e486588329 0x2605f8cdaf0e0dcc, 0⟩,
    ⟨checkFieldLiteral 0x59d72dfffbb04f58 0x56fae58e8b6dce19 0x2d96400ea378c36e 0x034236da1bae733c, checkFieldLiteral 0xcedd6d28b54b0cf5 0xae2ea04ce0f21512 0x2a4d7cae8307d127 0xdb4faa1f94fb8fa0, 0⟩,
    ⟨checkFieldLiteral 0xc3e426a3a00189ee 0xd1a6e51e16742c66 0x5300cbe99d26907e 0xc672d3c054e8d230, checkFieldLiteral 0xb1f91625d850922a 0xdc67f9a3e73669a7 0x9cac74bf5c9b2160 0x94fcbc74273feebf, 0⟩,
    ⟨checkFieldLiteral 0x0956c454c1190b52 0x1767e6aa05fc8eb2 0x291d5ff75fc5cdb7 0x198d5ceac79ba42a, checkFieldLiteral 0xe8ed372e3e3f780e 0x8662ff80a0ca7c7c 0xa669aa4e709eff6a 0x46389d1ecb48be36, 0⟩,
    ⟨checkFieldLiteral 0x7f0a5790effe0478 0xe2306db18d897c2d 0x7c4acc0be6ebcb10 0x89785d0b00b516c0, checkFieldLiteral 0x585ff39abd7de938 0x584855a0afdf5e99 0x749dacda252ce1f2 0x29e452b6fa1af34a, 0⟩,
    ⟨checkFieldLiteral 0xccc3738ee2a0c9a2 0x05381176d69f6f7b 0x59562e035a4a411b 0x143fb51e9157dc2d, checkFieldLiteral 0x26b9a21562cb8dc0 0xd3b7bb27a994cbfc 0xf90784151d3f42b9 0xeadb2628e14ba09a, 0⟩,
    ⟨checkFieldLiteral 0x204cc65e3d386b17 0xbb15328fac2174ed 0xe04044ccf0d7d01c 0xadfcc3abcf5749b5, checkFieldLiteral 0xef0297e0a2a243b4 0xf3d3114a76d9f162 0x6bf76932cace43ef 0x9db41614a2140dc3, 0⟩,
    ⟨checkFieldLiteral 0xe5ccab5542e3a47d 0x0decb02e9865ab97 0x4a87ec2774772012 0x837ab77bc295234d, checkFieldLiteral 0x3b5064bb4d372cec 0x1fd85cecdfb9165a 0x481e908b7093586c 0x9383d35a43d1b29a, 0⟩,
    ⟨checkFieldLiteral 0x69317640da449821 0x15ae3b7646288fb9 0xab466570034492ea 0x84b6a2306e683791, checkFieldLiteral 0xe5914b17f695a8d9 0x13b28f91917dbc2e 0x50e122b3d8eae087 0x487319e33beae1da, 0⟩,
    ⟨checkFieldLiteral 0xc65e5c173b6d1027 0x4839c44a179182b6 0xbb93d3c4884e01c7 0x440d5e1ca33f1a71, checkFieldLiteral 0xc8cf2fd1a85148cc 0xf6536ce8cfae63de 0x40f1f92fb1cc8c14 0x5b4281bc5d667ab6, 0⟩⟩⟩

private def checkTable8 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0xcbfc99c8ac1f98cd 0x523489054d7f0308 0xfaed8a9c1cc66021 0x9c3919a84a474870, checkFieldLiteral 0xbe7e5e03d4fc599d 0x905326f76c64c8e6 0x584f044bf260e641 0xddb84f0f4a4ddd57, 0⟩,
    ⟨checkFieldLiteral 0x5a21382120a959e5 0x91e1493a8b91d4cc 0x8de05f281d8e06bb 0x6057170b1dd12fdf, checkFieldLiteral 0xe899be932385a2a8 0x465152bc3ee24c65 0xadd9a2daf71df262 0x9a1af0b26a6a4807, 0⟩,
    ⟨checkFieldLiteral 0x1a1465482e4b5d37 0xba6c1b31cfbc8119 0x9dbc1eb3a3a7b8aa 0xb5fadb65d27b42e3, checkFieldLiteral 0x5fdd0fb008931d90 0xbf7cb19fc23aeccd 0x2f33e61bdce24f80 0x2c5edad29074ee25, 0⟩,
    ⟨checkFieldLiteral 0xb1a6973eecb94266 0x80cef0fba7d4df12 0x421439a4518da318 0xa576df8e23a08411, checkFieldLiteral 0xee8be11ae1b28ec8 0x432e10a7f514d9f3 0xc92b97afe58cd82c 0x40a6bf20e76640b2, 0⟩,
    ⟨checkFieldLiteral 0x34450a64322c384d 0x8de4f4745d3571c3 0xdd069c3defbed65d 0x06a53dc47ff23573, checkFieldLiteral 0xb14655bdce98408f 0x099227e27004273d 0x79b3459afbce1941 0xced206c887250437, 0⟩,
    ⟨checkFieldLiteral 0xba575d3315f957bc 0x4b941a51075f6d50 0xa4633b94ea662bba 0x4b74f96f2a765b8d, checkFieldLiteral 0x63985d94ac33ab52 0x5c70a7d4595038c8 0x978d660fb32fc749 0x33b62c07984da7d5, 0⟩,
    ⟨checkFieldLiteral 0xcb928fb7521b32bc 0x9577f6627ab73282 0x7b18d6716820fca3 0xf8027b7d802704e6, checkFieldLiteral 0x87992a893656bc72 0x1394962bfcab18cd 0x5b0e95dfd508f55e 0xf389e45a31c522ba, 0⟩,
    ⟨checkFieldLiteral 0x8f763889be58ad71 0xbb30d1f5cf9a3a20 0x0a05fe9629de8c38 0x7778a78c28dec3e3, checkFieldLiteral 0x3b513fc1fd9f43ac 0x87b38411ff24ac56 0xf7098e12f2ff5800 0x34626d9ab5a5b22f, 0⟩,
    ⟨checkFieldLiteral 0x37137c7869bc1cdc 0x83b9cc4501171c18 0xc7ab6d3c802f106c 0x89140585daf49a16, checkFieldLiteral 0x75810f2a8adee5da 0x33385d897c1d37f9 0x7ff85b75dddf74c8 0xa69390918c710cc8, 0⟩,
    ⟨checkFieldLiteral 0xa9af3241cbf05867 0x208d14f03c1a8671 0x7cb30209eac07a27 0xb249d899ecf657aa, checkFieldLiteral 0x0f276363417eec87 0x37bf158a37fe3e0f 0x9aaa16d5609b1a9d 0x00b6a4d8544c19e0, 0⟩,
    ⟨checkFieldLiteral 0x2f4989820b66823f 0xa5bbf2ed5a445fee 0x8236b6f95b14fa0f 0x1a4bcb42c6f20ee4, checkFieldLiteral 0xea33e847db99494f 0x205f4f3b7a56175f 0x99f927f67f686191 0x748024be4fadcf91, 0⟩,
    ⟨checkFieldLiteral 0xf32af9574c3824b2 0x3de426342293da68 0xaa64af8b989dc8bd 0xff745a21410aecac, checkFieldLiteral 0xa9eaac4bd8194604 0x3d187f1580c280ba 0x3bc0a60180b48a6a 0x3ebbf1d09566b626, 0⟩,
    ⟨checkFieldLiteral 0xbff35f9b54f09b99 0x03331da23bf46eb9 0xbdf1c7d3659cca25 0xf41a517008ebe569, checkFieldLiteral 0xe156e39f169e54e8 0xfe2bfca9baf6764e 0x3a4a84f45e095d87 0xab064dd9185c0e94, 0⟩,
    ⟨checkFieldLiteral 0xb5c5d87d4dbfba72 0xdbaba639694ca910 0x7f65340de0ce7cca 0x07dfbfcb2b8d809e, checkFieldLiteral 0xd20e01375118c5b4 0xb506d1f5fc5b5d90 0x7b11089c26bc1d4e 0xf2ac17b72095b210, 0⟩,
    ⟨checkFieldLiteral 0xd22dc61bdbebfd0e 0x169328a9e8746d37 0x2711b4e5e113e496 0xbc1d8a8b7061bc44, checkFieldLiteral 0x762fdee01a8fcd09 0x6091ba4243db02e1 0x4174d3dda0c44264 0x63c43c4c9f9fcdd9, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0xb09eda9c06d903ac 0xd5f96274e5ad7e5c 0x63729fd30e7afd2e 0x0928955ee637a844, checkFieldLiteral 0xc5180e935bcd091f 0xac3d26efa8a8d83f 0x27b78a13093a95ee 0xc25621003d3f42a8, 0⟩,
    ⟨checkFieldLiteral 0xd54242c1098d0aea 0x0e0fd8ce05626542 0xa58706511132d3fe 0x262bcc12ec4a9d6b, checkFieldLiteral 0x19becc75cfee7596 0x223c68db09e3f4ac 0xf1871eac30b09a45 0xa64617903ababdf5, 0⟩,
    ⟨checkFieldLiteral 0x97ab23ca1654905a 0x16e7dc9fb61b258d 0xa1e2b72a1efc85ee 0x56ac83a24a9df227, checkFieldLiteral 0xdcdefcfd0da9633e 0x3c30485bbe326013 0x8f085e412d7089bc 0xa5aea85caef13b03, 0⟩,
    ⟨checkFieldLiteral 0xc462c5591f42fc58 0x1c29ad55ddf69f5e 0x475da980b903ab3e 0x817a8ca7e3946a68, checkFieldLiteral 0x3e3b9d7a00cf8c19 0x5d21166c43ec10e5 0xb597643acd1704c3 0x84bc60d996f8b9c2, 0⟩,
    ⟨checkFieldLiteral 0xaa8bce2cd5ff8fac 0x844d5b987d8b3b9d 0xd356a2b4eaa6c572 0x9fbf9b81d2f89643, checkFieldLiteral 0xa36904e36cf48628 0xc1341120bfd5721f 0x4578d1a99a12e87f 0xb1b378a802155d2f, 0⟩,
    ⟨checkFieldLiteral 0x825efb5b704e904d 0x751b7b17c5ff7ff0 0xdb52e3d0c267dae6 0x99bacd9b7710567a, checkFieldLiteral 0x58b2d6a21ee5632b 0xf4007eed5f2a9533 0x022eaefc6f6ea262 0x37da1150722a4706, 0⟩,
    ⟨checkFieldLiteral 0x32d8fea4a2db3715 0x4c3061e31fb9c845 0x442004cc2fd4fb45 0xf6a05280ed07578e, checkFieldLiteral 0xba6fa08f54f6d648 0xdb87e746fef634ee 0x2d9fbf16d15e74f3 0xe985acaf0f0c0b76, 0⟩,
    ⟨checkFieldLiteral 0xe948e74023ca2326 0xa5cc84a273986e9a 0x595f275662804555 0xa96da9c36a5be67c, checkFieldLiteral 0x5f725bb82cd5845b 0x1d996cb29ffc57ae 0x2cf8c191ec39992a 0x0a65fe2c05640a1c, 0⟩,
    ⟨checkFieldLiteral 0x0afc3b3b84a92703 0xb2a02cbb2d246361 0x23cc816b2c4d8fc0 0x52a529be85621ff7, checkFieldLiteral 0xf2f60930b8bf633d 0x9076172b0ad2e9b8 0xc5e943e0f7a162ca 0x3c31b853457039ac, 0⟩,
    ⟨checkFieldLiteral 0x89f8171caf176ad3 0x6e6634b5e76bb436 0x242d5f2095624430 0xff3c61b6246f34bd, checkFieldLiteral 0xb1f96c8a375b9ff3 0xb1177059d3fb71de 0x8ce944f6ed220270 0x2ff0ba70dbbb79de, 0⟩,
    ⟨checkFieldLiteral 0x5c248e10a00ed9bf 0x3464d016ff9470d3 0xc3bde4b5e8967e32 0x4867c22b7bfb602f, checkFieldLiteral 0xaed6e99e1fa55f53 0xa34f13e158c0818a 0x7a01ff10909470b2 0xdb27ce028690be80, 0⟩,
    ⟨checkFieldLiteral 0x78008d6d653cc4c7 0xa86bfea92b4aac1b 0x66f98dc6898dd214 0xcfc1fad34fb78c7e, checkFieldLiteral 0x141ec64ada745ccf 0xb7e7ca9103f32482 0x0791098480f74918 0xdc9984bdd79e72ec, 0⟩,
    ⟨checkFieldLiteral 0x4cca7b5d2a677cfc 0x32d52db90b42c6d2 0x7f042265f9d2aedb 0xe4bc9114f1c89295, checkFieldLiteral 0xe565c341375a3e51 0x8eee9ce0d58c2501 0x76c38852b74e8599 0xc72169a155eb21ea, 0⟩,
    ⟨checkFieldLiteral 0x3d8fd5273c433c1a 0x27464208b1224cf1 0xab8c82ce10562be5 0xc3cf77621b58180c, checkFieldLiteral 0x83d5b7f7ad9eafaa 0x4a26dd8d41c7a247 0x9378b7e99edba6ca 0x259035615f5ed9ed, 0⟩,
    ⟨checkFieldLiteral 0xd78e15bf844aa29d 0xaa2a2a76a494c2b7 0x0b094db039bedb09 0xf1a895d5a3cc4cca, checkFieldLiteral 0x4a1340833c821784 0x5c8d3916d7bf0f98 0x286923459506d95e 0x9460df263389b50d, 0⟩,
    ⟨checkFieldLiteral 0x112171322b17e77f 0x6f582860051bee04 0xf4bf99fc1dada1be 0x24d01b1498d393dd, checkFieldLiteral 0x83bc03190a8f43d4 0xa4be81cd86878ccc 0xec72b761cf07d79c 0x9a867d4ca2d3ee95, 0⟩⟩⟩

private def checkTable9 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0x27aae75163d82751 0x5645b4a907ad3545 0x399064f3a0e3b285 0x85d0fef3ec6db109, checkFieldLiteral 0x82c237a24eb1f962 0x3e8751e968773315 0xe29d496e582cf566 0x1f03648413a38c0b, 0⟩,
    ⟨checkFieldLiteral 0x8f5404824526087e 0xfdfb6d8882da2030 0xc1c9b6041798b85d 0xff2b0dce97eece97, checkFieldLiteral 0x2c951e01f0c29907 0xc7b7ed6fb90e2ceb 0x8af4c4dc54d07936 0x493d13fef524ba18, 0⟩,
    ⟨checkFieldLiteral 0xa356f4c3a5a139af 0xf568a7b83e923d02 0xd75cefcaac62b87f 0xc055d12b291f0954, checkFieldLiteral 0xcf619ede52255f98 0xb71b17f1dbcc5761 0x595fa60cdd7c5979 0xca2145f73b59a0c3, 0⟩,
    ⟨checkFieldLiteral 0x780e5e2cf856e241 0x57f1ee148cd6dd28 0x9ed2b2e6301b212b 0x827fbbe4b1e880ea, checkFieldLiteral 0xd605b68baec293ec 0x7ff7a63186903166 0x71bef2c67d1d1268 0xc60f9c923c727b0b, 0⟩,
    ⟨checkFieldLiteral 0xe45d629c098d6c5a 0xce027bc85d00b05c 0xa44eeeaffe81422a 0xbd10f20127fcd15e, checkFieldLiteral 0x8de15a88b9e1a16e 0x6957a13bda0e317b 0x8e583dac74bbd19f 0x388bfabbeafb695c, 0⟩,
    ⟨checkFieldLiteral 0x3e4f593b8f70c6e6 0xba1e0aebf9163c4b 0x0c84fa2f1fee1569 0x2bb455306c96a751, checkFieldLiteral 0x0c7066d6e4425bac 0x462086183c499302 0xed1b840a251343dd 0xdfdb1a9b9b3b9ad0, 0⟩,
    ⟨checkFieldLiteral 0x9445b5000d5ce7b0 0xaf2816503631ce03 0x28fed3a89d8c7f69 0xb31602e28efaf40e, checkFieldLiteral 0x79f6f9103edfca7f 0xf407ffdd4cfcfc01 0xf77c44c6747f5da8 0xe06ebf9f05f35553, 0⟩,
    ⟨checkFieldLiteral 0x7f3b58fa2120e2b3 0x7a58fdce7f47f9aa 0xe7be4ae34ce6e521 0xeaa649f21f51bdba, checkFieldLiteral 0xd47a5305ba5ad93d 0x01a6b965f13f7e59 0xc69a80f89879aa5a 0xbe3279ed5bbbb03a, 0⟩,
    ⟨checkFieldLiteral 0x2c6801b0f9c32c51 0xa9906bd987029e87 0x82a709cb44b090a7 0x1138ed4c998327c3, checkFieldLiteral 0xfdfa873445bc90dc 0x378f3e8ab3644956 0xef43217891641a57 0xe1c813cde23e49df, 0⟩,
    ⟨checkFieldLiteral 0x1366c793e247faae 0x556cf83e176eb9fc 0x321890feef31a756 0xb3bf131dad86bdc9, checkFieldLiteral 0xa7db14d5190e0ef0 0x32117c52d4229001 0xfa03c7cea68433cf 0x31ee9716c06f49ad, 0⟩,
    ⟨checkFieldLiteral 0x3d763eacf6a902da 0x4265190d489fed60 0xbf20c8f528acf765 0xb7b370209542afb7, checkFieldLiteral 0xbedbc00a2d147438 0x43347019e7e5f87d 0x502f31de9569df6a 0xb82f01313b3fc550, 0⟩,
    ⟨checkFieldLiteral 0xde6b866afb58e17f 0xd03b689707ec75ac 0x77fa77a0519d4278 0x8892d861d23254b8, checkFieldLiteral 0xbaa362d7dc796dc5 0x53ef6595b1d2020e 0x6d99a392d1a2ad5f 0xfd7c071bf2d94b52, 0⟩,
    ⟨checkFieldLiteral 0xd065f0d2de7272b7 0x7918bd06210817ad 0x616ed53131351390 0x6aeb623ec559b4ad, checkFieldLiteral 0x3c35899122f681b7 0x86c158bd90549e6d 0xb6d11a54a69ae292 0x8dafbdfe0cf2dc87, 0⟩,
    ⟨checkFieldLiteral 0x19a8591abb30bdb3 0xdfa0caecc70d6af5 0x54e9601f31ca6e1a 0x19093539ffdcf4e1, checkFieldLiteral 0x532b1ef8d10cc2fa 0x42c21780580bb935 0x0793387b1f82de6a 0x940e72c09ebaff5c, 0⟩,
    ⟨checkFieldLiteral 0x0032fb9dca7e6dce 0x9f12df83e01f96ce 0xbf03e4d25e9381b0 0x42652c4d87764ae4, checkFieldLiteral 0xd2a253f824bfbd38 0xdbe377c72723e342 0x00f5b4c049b6fb6a 0x799368a8bd1c4fbb, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0x1e23632dda34d24f 0x41b6d8f0c9a13740 0x9391df6decf42ee5 0xe4a42d43c5cf169d, checkFieldLiteral 0x3a7f7131deba9414 0xe886eedfa8d8e4f1 0x26fc99ccfb8ad34c 0x4d9f92e716d1c735, 0⟩,
    ⟨checkFieldLiteral 0x3fe81b28a28d6b9b 0x9621c939ebf5bfdd 0x254cf4b3b58dd7ce 0x5e048f5bab459dd7, checkFieldLiteral 0xac8b53850e324aa6 0xedae11d23ad9ca6f 0xa9c7f6602065057b 0xfbb5d95fb9b0236f, 0⟩,
    ⟨checkFieldLiteral 0x3702944ca81a9835 0x700c22becf100f56 0x2e3b130e7487408a 0x08326f40bbef0ee9, checkFieldLiteral 0x49ec0710cde362f9 0xd4c40cdb039303c8 0x9c62ed8287271af9 0xb47a3fa6b2a86d20, 0⟩,
    ⟨checkFieldLiteral 0x5df7aa02ff4d1560 0x544c75df056b1159 0x84dffa2c1ecd41ac 0xbf1505e161ecbbba, checkFieldLiteral 0x002d9013b70c8ee6 0x7189ccec0af34270 0xf64c57ba1993e545 0xbc0fd49a78f65ee9, 0⟩,
    ⟨checkFieldLiteral 0x2fabbe7435bf056b 0xf00bafc81b61fb7b 0x5c02cd8ba73c19f4 0x1109037b82b54854, checkFieldLiteral 0xd8450af9c2c66aad 0x1f9ecef83cad0581 0xed58aaa70fca60dc 0x599915bdacead057, 0⟩,
    ⟨checkFieldLiteral 0xbdd78e2cfe9b11bb 0xe0bf52060a258d45 0x13f868ea646c50c2 0xbedbd434c3c3f7f2, checkFieldLiteral 0xc816ed29d94fee3c 0x36ac0b1f23f1d481 0x68310bc66ac942b7 0x36f3cc67fdc0c390, 0⟩,
    ⟨checkFieldLiteral 0x04c2d9fbd13996d5 0x2f592281c12e0391 0x49a560db5827edec 0x54f7f6b23337a564, checkFieldLiteral 0x93deda0edda7f19c 0x7aa2d9a16c89d57a 0xa7d04bf7a1a9f322 0x246feb9e7ad5f701, 0⟩,
    ⟨checkFieldLiteral 0xf95bce7e5130e669 0x7a1c9a155b4097a2 0x3df9e84648564432 0xaca0652c5a0093d6, checkFieldLiteral 0xda22e4d9a3131ffd 0x279aba915437d205 0x2b6ea682a3e5ec11 0x8839be1b6841fc43, 0⟩,
    ⟨checkFieldLiteral 0xe2e3030c658b3a02 0x0b7d87d063de152e 0x9cea022618660d4a 0xd2ea4290b29b6ba0, checkFieldLiteral 0xce7ea1a4444dda61 0x7727862f7b5c4ee4 0x752b305609a33924 0xc0e01ebd8286afee, 0⟩,
    ⟨checkFieldLiteral 0x0b5b0dcf8ba73a70 0xafe709080eaf45ad 0xc37bf36dd71e0425 0x02c8de3edb8010e1, checkFieldLiteral 0xd7f9e39207550c3c 0x437c697315e9c679 0x9aeee1547c7a4cce 0x15afb4e3e80de034, 0⟩,
    ⟨checkFieldLiteral 0x15d4b21a40393d48 0xc64ae2663cc1ad7e 0x656f837452449ec2 0x145385c7041e6840, checkFieldLiteral 0xd892570ed8ecac6f 0x29bfc73782050843 0xb85037945e1a5f64 0x06f43ea095d68a72, 0⟩,
    ⟨checkFieldLiteral 0x834ba4c92d45d32d 0x45456a204405d531 0xf923153e1eba98fc 0xed576a7377f7199f, checkFieldLiteral 0x76ae816fb35e5d49 0xf7787c569017a171 0xd271fcf9d51353ae 0x3b3a43526891984d, 0⟩,
    ⟨checkFieldLiteral 0x33b185ecbe840fb0 0x91de6e4c07b8d73a 0x5c5cb86cdeff3ad9 0x20d69b603bbcdea5, checkFieldLiteral 0xd8c68c0261cdafde 0x30ec5960104a6411 0x9f71480dadf7ee58 0xb4bf5f85fe8aa67f, 0⟩,
    ⟨checkFieldLiteral 0xa6925e397a6a05c8 0x0fd8fabf7fead44c 0xe58ff616e0ada80d 0x80c2fab3c3bde442, checkFieldLiteral 0x9dbcf5b602c08d8e 0xeb7d232fea1b7870 0xf62953071d9fb261 0x3b75ac8fa52dbe19, 0⟩,
    ⟨checkFieldLiteral 0x0bf92b792993a511 0x0ddedf05ff843bb2 0x83208b6a7355cc84 0x53ab8de4db88e7ae, checkFieldLiteral 0x0a4c29434f78a843 0xad77b090ac6c7984 0x93158ab77cdc424f 0x52a15cea868affc7, 0⟩,
    ⟨checkFieldLiteral 0x2662f854667103b5 0xb63c681697ae757e 0x716adbc51c647855 0x8ef0ad6ba7ef442f, checkFieldLiteral 0x882351826fa387fc 0x38c6b5e72a7e1b02 0x17ad3cbb7bd35a4a 0x469ec6fec7c06db9, 0⟩⟩⟩

private def checkTable10 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0x47173b9d4300bf19 0x92b53576a88fea49 0x54160fadab352b6b 0x1ec80fef360cbdd9, checkFieldLiteral 0x671cdc1cc107cefd 0x0146e77f6295a07b 0x2f3a4958a7abbf5e 0xaeefe93756b5340d, 0⟩,
    ⟨checkFieldLiteral 0x9ddb5928366642be 0xce3490717d58ba88 0x91b00af4680dfa8b 0x146a778c04670c2f, checkFieldLiteral 0xd0b297483d83efd0 0x0aaa971d2f7e5ed1 0xdd669827f9d4b287 0xb318e0ec3354028a, 0⟩,
    ⟨checkFieldLiteral 0xa5d60c17ac1ace69 0x673108c64e812b68 0x747adee21f066e56 0x8ce93b177b83e27f, checkFieldLiteral 0xdb88957bf3f4049a 0x2d447dbafaea00d4 0x5bc9ec18305509e5 0xe4586893d80526e2, 0⟩,
    ⟨checkFieldLiteral 0x6d76a8793180eef9 0x8d0012209a28b977 0x7e3acebb1aa07b12 0xfa50c0f61d22e5f0, checkFieldLiteral 0x38cd8d7d3f4f2811 0x5e683293a57a213b 0xb72cd2872281a68a 0x6b84c6922397eba9, 0⟩,
    ⟨checkFieldLiteral 0xf74131345a5cba14 0x7a28ba41f0565684 0xdc964138397cca13 0x770e03fae3ecd26f, checkFieldLiteral 0xfc15495eb5a15a65 0x7fd3d8bc5feea53f 0x43a7c7f1c1b8e5ac 0x8f4d88d0d5a16807, 0⟩,
    ⟨checkFieldLiteral 0xa97a754dae842fc3 0xdd36265c0001ad83 0x26ed00c729da377f 0x19fc3696c8a17764, checkFieldLiteral 0x00ba1cfd6d83e223 0xb4073603c8fca885 0xf28dd51c84c3bb01 0x06676bf6d0b9ed91, 0⟩,
    ⟨checkFieldLiteral 0x49b908230a8e1b96 0xe0d59150ac89baa8 0xe2cb92a1f4eadf41 0xb64de1c5d03b5a1d, checkFieldLiteral 0xeab9a0aaacdf5611 0x87a7e2958a87edcc 0x5fc55f8111f71be7 0x4f5933644eff7862, 0⟩,
    ⟨checkFieldLiteral 0x0e53d32b5f067ec2 0x1a288ab5d5bba522 0xb1a5bf6b7d88e842 0xda1d61d0ca721a11, checkFieldLiteral 0x655fba0f1ad836f1 0x66a73899d279b48a 0x79c0766161c91e29 0x8157f55a7c99306c, 0⟩,
    ⟨checkFieldLiteral 0xa23d4db108c722d3 0xce1deb37895bf86b 0x651b695acc7d73d4 0x8af1f48cfc284d13, checkFieldLiteral 0xf692520d59b830b6 0xbd8319552e56d320 0x93dd98596df921bc 0xa7af5ba49e9a0739, 0⟩,
    ⟨checkFieldLiteral 0xfb3a8855ac295e00 0x44384a88ba3b6fbe 0x90cf057e42ebce02 0xd92d4f6785ae8ae8, checkFieldLiteral 0x03811a6105fd6287 0x26641b4e4b187f6c 0x0daf17e8f8cc762a 0x208857d00ce9c878, 0⟩,
    ⟨checkFieldLiteral 0xaa473309c1149566 0x88f4c3c2b245110f 0xddf4c5d487107da2 0xd844914d0bc831bb, checkFieldLiteral 0xc3e9f583e6912999 0xf5de3c4b80ecd8e0 0xfa49c25785bc6d19 0x5be0fe0744d8c9e7, 0⟩,
    ⟨checkFieldLiteral 0xa234f2b73251823c 0x6ed0db382eae4cda 0xf85e444f8c52ec6d 0xce6f0249772172d4, checkFieldLiteral 0x10152e8851e1b549 0xa7f9cd0e4fe013bd 0x6ab94cf1d6cf4cad 0x93a5e1c59b070a16, 0⟩,
    ⟨checkFieldLiteral 0x5ea6b228b7835db0 0x57c74e646feb360c 0x662c8ef7778099fd 0x95fcbf2dc58b1de2, checkFieldLiteral 0xb047cd4342493a43 0xc28dd8517ab4bef7 0x4b96bae7502f382b 0x3ae2775e5b494f94, 0⟩,
    ⟨checkFieldLiteral 0x57819ca60fa7614f 0xe25f20b4eecf7f43 0xffbde4ef41a389f0 0xbe3eeb1f9bb44bcf, checkFieldLiteral 0x97ff52ea7d4737d2 0x2e50866105a4411b 0x294baef29c63d213 0x8cda6612f3811f20, 0⟩,
    ⟨checkFieldLiteral 0xd62bcb577e4f3a0c 0x1ab40eb7eb9c8735 0xe128c544d169d602 0x354402135c84f8e1, checkFieldLiteral 0x117ca1e843c144a7 0xbcdbbb03143411fc 0x3b80d21a5fba487b 0x70091d22dc1e82d0, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0x2a73b0610d064e13 0x15311de0446f1e06 0x7215ff98e8fd4166 0xa8e282ff0c970690, checkFieldLiteral 0xcef7c73111f4cc0c 0x8b679a3e50dd6bd6 0xabfb7f3c5b251588 0x7f97355b8db81c09, 0⟩,
    ⟨checkFieldLiteral 0xa420fe6b3ac6edcd 0x250665c2da73fa06 0x2a3c8bdabc25dabd 0x58b06a57f0a4a4f3, checkFieldLiteral 0x7e4ef8e10ae918f0 0x011643379a74a98b 0xafa8f1b4d99b8726 0xb4a8d1f904bbf163, 0⟩,
    ⟨checkFieldLiteral 0xeb186d6f496d0ccf 0x2920801dfd6d5321 0x0b0b1bfbec6b7865 0xbe20271245897a6b, checkFieldLiteral 0xb9bb834397975214 0x57c68ad6253c2996 0x9b5fce17558ac579 0x3443158bf10be354, 0⟩,
    ⟨checkFieldLiteral 0x9bb373597ef57e03 0xe6215c23fa00d954 0xbd75f93c162b78d2 0xcc7ad12daf95774d, checkFieldLiteral 0x03c41755dee4112b 0x9f07b524f679f65e 0xe680fce929096945 0xd0e5e30d9c845492, 0⟩,
    ⟨checkFieldLiteral 0x69351305bb21178a 0x27c1085c36fa2c82 0x9cd1273a0e0d83a5 0xfd860c694056bd70, checkFieldLiteral 0x06d3dccfe702696d 0x05d0aa23670c2d05 0x7c6d556438ca47ae 0x455f58df8a690c50, 0⟩,
    ⟨checkFieldLiteral 0x9e3600a9615356db 0xaa3a1b3b274864ca 0x63c590c78956cdfd 0xf9e2ff03dd0762e7, checkFieldLiteral 0xc06a93fc95fbba8a 0xb8dcfb9445517a95 0xeee512dfcc7d9597 0x432e293966d611e1, 0⟩,
    ⟨checkFieldLiteral 0x1a201a233c217cc3 0xabe577476e18aba7 0x7eba76dd74f1419b 0xd4ac4fb13e88aa8f, checkFieldLiteral 0x4b9b2b415b38dab0 0xd4aaafe24f6a72f2 0x932ba3c70e9bd4d0 0x8c1e173ebe235a25, 0⟩,
    ⟨checkFieldLiteral 0xfc01e94bb156f8ec 0xad4207b455457d15 0xe508b88ff908e9e2 0x55616ab9c132204c, checkFieldLiteral 0x8ec8db866fee51e1 0x03afda8d33989b59 0x9b627daab9618cc6 0x262834ffe67b267f, 0⟩,
    ⟨checkFieldLiteral 0x461a44dd1c84df4d 0x8436c50ca9ea8799 0xe5a075af0a999ef2 0xcc32275935d5877a, checkFieldLiteral 0x175b131a3c28142b 0x0b771fba8cb110b7 0x3354a8fa692a125e 0xc56087649f63cc7a, 0⟩,
    ⟨checkFieldLiteral 0x6101ea1b357f736f 0xc02aa03b97cf7289 0x7b0c73a210ef8886 0xc01fe8a904cd2d09, checkFieldLiteral 0x4efbdd92944b1592 0xb1950f443fc5e0c3 0x1e20dfc15195d807 0xaf676f9ec866b154, 0⟩,
    ⟨checkFieldLiteral 0xf6aa0516a82261e8 0x5868b1ff65e26950 0xd6bab66fccf87563 0x1bf2a813d97121a6, checkFieldLiteral 0x0fd386758a125f9c 0x6bf6fe32265d32f9 0xd6ce5d9a0d25f294 0xf5c78832b076317a, 0⟩,
    ⟨checkFieldLiteral 0xd7861f91ab1ecfd6 0x4605e3f2d19eee28 0xf2374252e042187e 0xa27b8b8a471018b7, checkFieldLiteral 0x2d695f0f535de753 0x7d378647dbc13ff4 0xf10405782e14a648 0x9d48a16a8a728dbf, 0⟩,
    ⟨checkFieldLiteral 0xb5d769f982c662e3 0x7dc11105cb9095e4 0x78532025dfbb292f 0x8192784350b48038, checkFieldLiteral 0x191d3562b1d9d704 0x7df9d2aa54f24934 0xf72483252b6ab3db 0xa725976d7c21c072, 0⟩,
    ⟨checkFieldLiteral 0xa2e7965229dea1db 0xa859fa4a92ea0815 0x835abdcf1a9d4f3a 0x63352ad52b11530e, checkFieldLiteral 0x62065758f62b38d5 0x04f9e83e4196c232 0xda9b5764932625b3 0xe2abafab715be992, 0⟩,
    ⟨checkFieldLiteral 0xabd21b4110a23c7e 0x02fc9177a5870172 0x6d024e1565d6aaa2 0x9f5992b4738a9234, checkFieldLiteral 0xe902058929df9914 0x173acd0815036218 0xa8fce6538599ed3f 0x13d4e629bafaa755, 0⟩,
    ⟨checkFieldLiteral 0x58d24cf29f3c51e7 0x8081c03aa68d02f8 0xefbcd030b6909baf 0x9fe3f11c79a56ce5, checkFieldLiteral 0xb4642a803f22e8c2 0xbdf15df76ccaac93 0xb6fde73fd7c796cb 0x7060ce2c02a3ae60, 0⟩⟩⟩

private def checkTable11 : CheckTable32 :=
  ⟨⟨Affine.infinity,
    ⟨checkFieldLiteral 0x22f382de8319497c 0x5d59b1fa512508c0 0x2d39e56e6913cab1 0x174a53b9c9a28587, checkFieldLiteral 0x83da13ac079afa73 0x646b3a1d8cb98543 0x57b4155f2c47f9e6 0xccc9dc37abfc9c16, 0⟩,
    ⟨checkFieldLiteral 0x884fdff09475b7ba 0xe039e730e4918b3d 0x3d3e57edf5018cdb 0x959396981943785c, checkFieldLiteral 0xe9b8abf87524f2fd 0x9c653f64c8709385 0x8ba0386a4b9cd684 0x2e7e552888c331dd, 0⟩,
    ⟨checkFieldLiteral 0x033013c410914485 0xda2d80fb5a74e8f4 0x2c2cb8f0f7f90340 0x56529a008fb3a4a3, checkFieldLiteral 0x9a7723f1d627585b 0x8d59b2a98b541db7 0x3a7d37e1fcf549ae 0x9d181d75af477919, 0⟩,
    ⟨checkFieldLiteral 0xbb51340c9d82b151 0xcca0a43d561fba2d 0xd645a1153b109a8f 0xd2a63a50ae401e56, checkFieldLiteral 0xd4142174dcf89405 0xa70f750af484ca52 0x565aee58b2948220 0xe82d86fb6443fcb7, 0⟩,
    ⟨checkFieldLiteral 0x420a948d1146904b 0xfabc054deaa13039 0x221ad15829cef632 0xb155d10e3dd61afb, checkFieldLiteral 0xff19253738201c3a 0x89493929c79d3b98 0x6158f499ac4f09cc 0xdc1d9cb7f987447f, 0⟩,
    ⟨checkFieldLiteral 0x5c9a0ea9bc19070e 0x823b74326a6a9086 0xe726b9b9154854f8 0x168668ed37444bfd, checkFieldLiteral 0x010a6419b352a58f 0x293b3ecc23f73314 0xa1e9e6e92625862a 0x3b9892024c5689fa, 0⟩,
    ⟨checkFieldLiteral 0x24ddf31099486ded 0xf4941a5345b520d2 0xfe1ede2a35760070 0x0c7b6a8c7ad6cbc6, checkFieldLiteral 0xc88fdef6fc958513 0xef50bfc15446385d 0x84294ef09643d2fd 0x2dcebdd1bc58c428, 0⟩,
    ⟨checkFieldLiteral 0x3436f9b45617e073 0x6bacbdbd3839317b 0x90ee7896d7cfdc86 0x64587e2335471eb8, checkFieldLiteral 0x58299e5e9faf6589 0x85b90a39133aeab3 0xae96dd6447c299a1 0xd99fcdd5bf6902e2, 0⟩,
    ⟨checkFieldLiteral 0x64fc7d073ff1c796 0xc17030a65bf639c1 0x3d56155c7b28af9b 0x437fded6168e60b8, checkFieldLiteral 0xb3d5eafbb7dbee54 0xa69052b1def26f91 0xa0250f25894c6a28 0x227a4c2a963ee3cd, 0⟩,
    ⟨checkFieldLiteral 0x650fb24136e9ab20 0x1b1eb8c3e25057b8 0x5c1e8f142608c2f5 0xc34f2fb3d74ebd1e, checkFieldLiteral 0xdf02440571110e6e 0xea629a5e78cf3272 0x4291ba6c532b9f76 0xce820206d8fc3539, 0⟩,
    ⟨checkFieldLiteral 0xbcc99c73c705607b 0xec8b331568ca70e0 0x2cf10fe7568a562d 0x2ed44e92cf3a0abd, checkFieldLiteral 0x4887286255c273ba 0x068c6c72cd66a711 0x73c8614d027e5849 0xd7d660d8e4b27d8f, 0⟩,
    ⟨checkFieldLiteral 0xf4e8a9dcfcc48984 0xeaad92861d87fd33 0x232093e6b59c6503 0x338bf16612dfdb38, checkFieldLiteral 0x02cfa1bba03d6ade 0x2f7ba2ac32d3f990 0xd8a74e2d174607bb 0x2eb30c4572b4b364, 0⟩,
    ⟨checkFieldLiteral 0xc357400e0be2b3a8 0x0619d90c59ce7147 0x47a72dbee1e4cef1 0x0a796d1668ea9c8a, checkFieldLiteral 0xa6821054cc24e884 0x6fc46af4c4a2ab8f 0xea70a2b2b333cd54 0x8e2a451c7ff4fcd7, 0⟩,
    ⟨checkFieldLiteral 0xceb482125afcbe9a 0x32a0b7746176d40c 0x05c5f0523aa2ad97 0x9d321d4cfddb96b3, checkFieldLiteral 0x72fc183c16a075a1 0xb5b6b75a40c92b55 0xa4e803eb4be689f1 0x74e7f277c90af0ce, 0⟩,
    ⟨checkFieldLiteral 0x1f27a1bf3128fb37 0x9301bd9e63f89de6 0x5faf2f592a2a16a7 0xfc70e6a04a953b5a, checkFieldLiteral 0x12c358401ba14e03 0x59f653cc37961a08 0x6f36caf75b8ff061 0x1c19bdd183b2cf59, 0⟩⟩,
   ⟨⟨checkFieldLiteral 0x358d6c86dd45e458 0x2f0aa6cea250e7fd 0xb3a546d3e549de04 0x8481bde0e4e4d885, checkFieldLiteral 0x6d64b1b59779057e 0x900a79c42b262e55 0x84a25bf39cecb2ca 0x38ee7b8cba5404dd, 0⟩,
    ⟨checkFieldLiteral 0x19e80d838ad83c16 0xab1a4389255d8290 0x480924e76f80eab3 0x2dc850b4be42e442, checkFieldLiteral 0x50a69dc8f335afbc 0x2dbf06311e456bdd 0x11a6fdff0bb0e08d 0x4be204677854a3a6, 0⟩,
    ⟨checkFieldLiteral 0xeaa8759669ee8efc 0x1c5bbe11e1f9192b 0x5ec44c09686d618d 0x3bce8f87d0078a69, checkFieldLiteral 0x8bc9579022dfc0fc 0x55dfc2704decdcd9 0xdac3425d0aafff22 0xe327f8e337720099, 0⟩,
    ⟨checkFieldLiteral 0x2b11c7e1982cbf5c 0x09a06555f144f534 0xeb58b22ec022e18a 0x6320caf6a51d3f35, checkFieldLiteral 0xc51455021c04650c 0x3664f415425585ee 0x4576a245162073ca 0xd6346d3a61bfea6d, 0⟩,
    ⟨checkFieldLiteral 0x6f0ab702fe018e3d 0x0a575a1e1779e1a1 0xde07819ee6478214 0xf26766de1ce1826a, checkFieldLiteral 0x2cc959906b7ffacf 0xa97f3bf73f475a79 0x8022d684e958fb60 0xbf9924b9da66b4b3, 0⟩,
    ⟨checkFieldLiteral 0x49154ccdf2cd7a2e 0x0819066d17f08261 0xd08f34f5e83e9802 0x1b4fffaa774ad539, checkFieldLiteral 0x3da435306ee73d4d 0x5d073d3b15525cee 0x3b318be5c8f2d69f 0x6500082f41e43b9e, 0⟩,
    ⟨checkFieldLiteral 0x76b2bbc2589f7505 0x46882aab86e74c3a 0x52b47f13a46e6ab3 0x6746d3b1a3cf38f5, checkFieldLiteral 0x896c24f34c33e187 0xb9a65adf49ff96f7 0xf675d5ae2502a2ae 0x23fda8a283e90b50, 0⟩,
    ⟨checkFieldLiteral 0x8c91492350c545cf 0x759ed69564d23f06 0xcec75c1a3ee099d6 0x17c3c7827842da29, checkFieldLiteral 0x0d25c8910e7c6259 0xdaad61b5236b234d 0xb4fd5086288c2b4e 0x1bfbad665c9e0b7d, 0⟩,
    ⟨checkFieldLiteral 0xa1e20ea8eb4f024f 0xc43ef9b69d1b87d2 0x555edc6e0251e7d2 0x3eee1e56cfc9b926, checkFieldLiteral 0xcfd38d31d0bfa108 0xd223fae48ed8432d 0xe4bb986be50f84b2 0x4ccc90a8d08c052e, 0⟩,
    ⟨checkFieldLiteral 0x0bd96cf0126d88d2 0xf9cb26ecbf13b4b0 0x058f93ee10397084 0x973b244698742ae9, checkFieldLiteral 0xb0fbb7a18d07f654 0x99f62171b31ab962 0xb335f5e6cf1e51de 0x407f05ed451c30ad, 0⟩,
    ⟨checkFieldLiteral 0xed8e87e7e39e16f8 0xc0087f7d62bd8dd0 0x14e9141c678dc54e 0x836e5155cc2363c2, checkFieldLiteral 0x1da221ed1f57b4fd 0x0cd583b14a18fcc0 0x5a95afdccae25800 0x9e210048db395d70, 0⟩,
    ⟨checkFieldLiteral 0x1de38e6930ae4e33 0x0a37bfd00d8af906 0x64eb381c07e176c8 0x7febbc06c240f6be, checkFieldLiteral 0x42ad9e67a01312c6 0x0dcb26b53cb47760 0xd9046f92a4845964 0xb42d0a3752f7b29d, 0⟩,
    ⟨checkFieldLiteral 0x405abb8386058381 0x2e4990b4e980d9c8 0x075ac9ec30370006 0x7efa20db06514e45, checkFieldLiteral 0x86668a56b41d5aed 0xb2946775ee815306 0xaa9b98a48039bac7 0x6cb0ae9da3cea5d3, 0⟩,
    ⟨checkFieldLiteral 0x91bc0166fed74fde 0x3899099eb5ea7451 0x964d4503c90c00e6 0xcd68e73282c9ec01, checkFieldLiteral 0x0e0a9eb5e97bbf6b 0x0238795e65e470f7 0xab934f5cb3bb5685 0xb267730d149f18f1, 0⟩,
    ⟨checkFieldLiteral 0xa9938e0eb236c8f9 0x0c1457ee31f2166d 0xda9669cf9f02b84c 0x89d827a78e07fcdf, checkFieldLiteral 0x015bf89804fefdb7 0x38da3052b76a7145 0x1f95fd6c8f13d4b0 0xe12e7596af8391ba, 0⟩,
    ⟨checkFieldLiteral 0x4d0fbc0a28c1e51d 0x25df47ef2cd3b075 0x900a5a3a75e99b90 0xd035a057d79fc095, checkFieldLiteral 0x4e0f26f16f7be5b7 0xb2b8a5c1c888cc76 0xf2bcaa4129a82329 0x1b7b8eac544ad82d, 0⟩⟩⟩

private def checkTable12 : CheckTable16 :=
  ⟨Affine.infinity,
    ⟨checkFieldLiteral 0xbcd6303f6caf666b 0x7ffcfed3c4b1ce30 0x62b6979ae817f463 0x13464a57a78102aa, checkFieldLiteral 0x3f495a907f6ecc27 0x48f300a81d0942e1 0xef7e433453ccb0ca 0x69be159004614580, 0⟩,
    ⟨checkFieldLiteral 0xcada3a0d2d83f366 0x0cd9ccede2f28588 0x9aef430bcc1dc97a 0xbc4a9df5b713fe2e, checkFieldLiteral 0xd758d666581f33c1 0xa6e8a9fbfa547b16 0x383937adf4b798ca 0x0d3a81ca6e785c06, 0⟩,
    ⟨checkFieldLiteral 0x800a88bd7786bd4d 0x87b35d8f9bd8828e 0xbe458b4aa0e0ddbb 0xaec088f5698e2606, checkFieldLiteral 0x655021f2d3b1b8e2 0xbb37a81af4b9b505 0x50988382c35a4fa9 0xf895f816bc97f23f, 0⟩,
    ⟨checkFieldLiteral 0x954ab30fe5324caa 0x694b65e30a9472a3 0xd23d8c749452a32e 0x8c28a97bf8298bc0, checkFieldLiteral 0x9e71dc73cbef9482 0x7ae784f0451cb945 0x378fedf31f7cc0eb 0x40a30463a3305193, 0⟩,
    ⟨checkFieldLiteral 0xf19826eb067554e7 0x1654fd34d1f714d6 0xead6a81ab0532baf 0xd055624fed8e87df, checkFieldLiteral 0x48ec88d36c9e0111 0x5cf7615d9c8b6697 0x8c1fb4abad95d763 0x44fde171b69c2471, 0⟩,
    ⟨checkFieldLiteral 0xa4cbb18b55304217 0x60aa4f2c16fd5806 0x62bf54078e96f78b 0x354a5c81ed5e7dd9, checkFieldLiteral 0x0d962e79ac4d4465 0xd28a1813718aa501 0x7025980cb932ded0 0xdeec3a1469f9d66e, 0⟩,
    ⟨checkFieldLiteral 0x1222865685473e13 0x59902a7f3de0c1d8 0xb00f756bfdba4cb2 0x7d527d9aa9617d58, checkFieldLiteral 0x72a34bc684c7fa0e 0x8a966fdc4868b83e 0x2a45e8e57352c809 0x25619b2a2946b34c, 0⟩,
    ⟨checkFieldLiteral 0x48c4ba111faccae0 0x3c8b350c5a4bb337 0xc1dd94ce4f071fd2 0x08ea9666139527a8, checkFieldLiteral 0x55af34a30e62b945 0x35b783be9cf0f8e9 0xe24e7c0cfb95c5d7 0x620efabbc8ee2782, 0⟩,
    ⟨checkFieldLiteral 0x10056b654f71d1d1 0x2ac36cdfa9a440f1 0xb836b9179ff11d8f 0xc0790e2ddf95f714, checkFieldLiteral 0xcbdeaa86c7dbeaea 0x916f330983114d0e 0xe4c896175fa48407 0x9f2ac6c0501c0822, 0⟩,
    ⟨checkFieldLiteral 0x9f5fd757da136d46 0xd4d0c4e5e4fae9b7 0x3127bfdbf5feb35a 0x2e2d69d17d551513, checkFieldLiteral 0x127aa19bd08422c1 0xe379d1289a7a9c5b 0xe7e48f5b1e421fd9 0x09f2241733457941, 0⟩,
    ⟨checkFieldLiteral 0x86890ffb88cb0ebb 0x86b0e3e00c1c7ebb 0xa2513856ac9dfdad 0xe8633c6f26202e3e, checkFieldLiteral 0x1783bf5b134e4c4b 0xab49c82cc6122ca1 0x24d7f3a876823c36 0x1219b54559fb8d8e, 0⟩,
    ⟨checkFieldLiteral 0x7293914c1a8b8a62 0x7c2343a4b6cffe47 0x07dbe1023981bc91 0x10047cff44d4a415, checkFieldLiteral 0x7c99134c377e4885 0x4aab73ab8fdf0cd0 0xe7584f9b1e733dbd 0x602ac094a89d35e5, 0⟩,
    ⟨checkFieldLiteral 0x434e76ade0247e16 0x6240aeab281fa2fd 0xb3796fc871bb01b3 0xe6500f1020743b9e, checkFieldLiteral 0x79d197443ac04fba 0xc5a13fdbcec4d0c6 0x974877a3272dd92a 0x849ba1e155be2b7c, 0⟩,
    ⟨checkFieldLiteral 0x954eb3a4668b7a52 0xea96f1b6c77b60ad 0xe769ae524d575cd7 0x11bfac29f82ba42d, checkFieldLiteral 0x2f286a50715b3a3c 0xefa636a09c5538fe 0xdb2add4f81a1f26a 0xbb6ddca99dd698be, 0⟩,
    ⟨checkFieldLiteral 0xad03f8ff07a311e5 0xc1bbab0b76aa56ad 0xbc9e917052298559 0x13c2a7908375a1ff, checkFieldLiteral 0x4f63928b74ca5e5a 0x4aa90b30f2228071 0x611d7e0282d11326 0x699e7c28954b48f2, 0⟩⟩

@[noinline] private def checkRow0 (scalar : Words) (acc : Jacobian) : Jacobian :=
  let digit := (scalar.bit 0) ||| (scalar.bit 4 <<< (1 : UInt64)) ||| (scalar.bit 8 <<< (2 : UInt64)) ||| (scalar.bit 12 <<< (3 : UInt64)) ||| (scalar.bit 16 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable0 digit)
  let digit := (scalar.bit 20) ||| (scalar.bit 24 <<< (1 : UInt64)) ||| (scalar.bit 28 <<< (2 : UInt64)) ||| (scalar.bit 32 <<< (3 : UInt64)) ||| (scalar.bit 36 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable1 digit)
  let digit := (scalar.bit 40) ||| (scalar.bit 44 <<< (1 : UInt64)) ||| (scalar.bit 48 <<< (2 : UInt64)) ||| (scalar.bit 52 <<< (3 : UInt64)) ||| (scalar.bit 56 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable2 digit)
  let digit := (scalar.bit 60) ||| (scalar.bit 64 <<< (1 : UInt64)) ||| (scalar.bit 68 <<< (2 : UInt64)) ||| (scalar.bit 72 <<< (3 : UInt64)) ||| (scalar.bit 76 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable3 digit)
  let digit := (scalar.bit 80) ||| (scalar.bit 84 <<< (1 : UInt64)) ||| (scalar.bit 88 <<< (2 : UInt64)) ||| (scalar.bit 92 <<< (3 : UInt64)) ||| (scalar.bit 96 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable4 digit)
  let digit := (scalar.bit 100) ||| (scalar.bit 104 <<< (1 : UInt64)) ||| (scalar.bit 108 <<< (2 : UInt64)) ||| (scalar.bit 112 <<< (3 : UInt64)) ||| (scalar.bit 116 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable5 digit)
  let digit := (scalar.bit 120) ||| (scalar.bit 124 <<< (1 : UInt64)) ||| (scalar.bit 128 <<< (2 : UInt64)) ||| (scalar.bit 132 <<< (3 : UInt64)) ||| (scalar.bit 136 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable6 digit)
  let digit := (scalar.bit 140) ||| (scalar.bit 144 <<< (1 : UInt64)) ||| (scalar.bit 148 <<< (2 : UInt64)) ||| (scalar.bit 152 <<< (3 : UInt64)) ||| (scalar.bit 156 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable7 digit)
  let digit := (scalar.bit 160) ||| (scalar.bit 164 <<< (1 : UInt64)) ||| (scalar.bit 168 <<< (2 : UInt64)) ||| (scalar.bit 172 <<< (3 : UInt64)) ||| (scalar.bit 176 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable8 digit)
  let digit := (scalar.bit 180) ||| (scalar.bit 184 <<< (1 : UInt64)) ||| (scalar.bit 188 <<< (2 : UInt64)) ||| (scalar.bit 192 <<< (3 : UInt64)) ||| (scalar.bit 196 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable9 digit)
  let digit := (scalar.bit 200) ||| (scalar.bit 204 <<< (1 : UInt64)) ||| (scalar.bit 208 <<< (2 : UInt64)) ||| (scalar.bit 212 <<< (3 : UInt64)) ||| (scalar.bit 216 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable10 digit)
  let digit := (scalar.bit 220) ||| (scalar.bit 224 <<< (1 : UInt64)) ||| (scalar.bit 228 <<< (2 : UInt64)) ||| (scalar.bit 232 <<< (3 : UInt64)) ||| (scalar.bit 236 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable11 digit)
  let digit := (scalar.bit 240) ||| (scalar.bit 244 <<< (1 : UInt64)) ||| (scalar.bit 248 <<< (2 : UInt64)) ||| (scalar.bit 252 <<< (3 : UInt64)) ||| ((0 : UInt64) <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable16 checkTable12 digit)
  acc

@[noinline] private def checkRow1 (scalar : Words) (acc : Jacobian) : Jacobian :=
  let digit := (scalar.bit 1) ||| (scalar.bit 5 <<< (1 : UInt64)) ||| (scalar.bit 9 <<< (2 : UInt64)) ||| (scalar.bit 13 <<< (3 : UInt64)) ||| (scalar.bit 17 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable0 digit)
  let digit := (scalar.bit 21) ||| (scalar.bit 25 <<< (1 : UInt64)) ||| (scalar.bit 29 <<< (2 : UInt64)) ||| (scalar.bit 33 <<< (3 : UInt64)) ||| (scalar.bit 37 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable1 digit)
  let digit := (scalar.bit 41) ||| (scalar.bit 45 <<< (1 : UInt64)) ||| (scalar.bit 49 <<< (2 : UInt64)) ||| (scalar.bit 53 <<< (3 : UInt64)) ||| (scalar.bit 57 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable2 digit)
  let digit := (scalar.bit 61) ||| (scalar.bit 65 <<< (1 : UInt64)) ||| (scalar.bit 69 <<< (2 : UInt64)) ||| (scalar.bit 73 <<< (3 : UInt64)) ||| (scalar.bit 77 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable3 digit)
  let digit := (scalar.bit 81) ||| (scalar.bit 85 <<< (1 : UInt64)) ||| (scalar.bit 89 <<< (2 : UInt64)) ||| (scalar.bit 93 <<< (3 : UInt64)) ||| (scalar.bit 97 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable4 digit)
  let digit := (scalar.bit 101) ||| (scalar.bit 105 <<< (1 : UInt64)) ||| (scalar.bit 109 <<< (2 : UInt64)) ||| (scalar.bit 113 <<< (3 : UInt64)) ||| (scalar.bit 117 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable5 digit)
  let digit := (scalar.bit 121) ||| (scalar.bit 125 <<< (1 : UInt64)) ||| (scalar.bit 129 <<< (2 : UInt64)) ||| (scalar.bit 133 <<< (3 : UInt64)) ||| (scalar.bit 137 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable6 digit)
  let digit := (scalar.bit 141) ||| (scalar.bit 145 <<< (1 : UInt64)) ||| (scalar.bit 149 <<< (2 : UInt64)) ||| (scalar.bit 153 <<< (3 : UInt64)) ||| (scalar.bit 157 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable7 digit)
  let digit := (scalar.bit 161) ||| (scalar.bit 165 <<< (1 : UInt64)) ||| (scalar.bit 169 <<< (2 : UInt64)) ||| (scalar.bit 173 <<< (3 : UInt64)) ||| (scalar.bit 177 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable8 digit)
  let digit := (scalar.bit 181) ||| (scalar.bit 185 <<< (1 : UInt64)) ||| (scalar.bit 189 <<< (2 : UInt64)) ||| (scalar.bit 193 <<< (3 : UInt64)) ||| (scalar.bit 197 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable9 digit)
  let digit := (scalar.bit 201) ||| (scalar.bit 205 <<< (1 : UInt64)) ||| (scalar.bit 209 <<< (2 : UInt64)) ||| (scalar.bit 213 <<< (3 : UInt64)) ||| (scalar.bit 217 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable10 digit)
  let digit := (scalar.bit 221) ||| (scalar.bit 225 <<< (1 : UInt64)) ||| (scalar.bit 229 <<< (2 : UInt64)) ||| (scalar.bit 233 <<< (3 : UInt64)) ||| (scalar.bit 237 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable11 digit)
  let digit := (scalar.bit 241) ||| (scalar.bit 245 <<< (1 : UInt64)) ||| (scalar.bit 249 <<< (2 : UInt64)) ||| (scalar.bit 253 <<< (3 : UInt64)) ||| ((0 : UInt64) <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable16 checkTable12 digit)
  acc

@[noinline] private def checkRow2 (scalar : Words) (acc : Jacobian) : Jacobian :=
  let digit := (scalar.bit 2) ||| (scalar.bit 6 <<< (1 : UInt64)) ||| (scalar.bit 10 <<< (2 : UInt64)) ||| (scalar.bit 14 <<< (3 : UInt64)) ||| (scalar.bit 18 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable0 digit)
  let digit := (scalar.bit 22) ||| (scalar.bit 26 <<< (1 : UInt64)) ||| (scalar.bit 30 <<< (2 : UInt64)) ||| (scalar.bit 34 <<< (3 : UInt64)) ||| (scalar.bit 38 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable1 digit)
  let digit := (scalar.bit 42) ||| (scalar.bit 46 <<< (1 : UInt64)) ||| (scalar.bit 50 <<< (2 : UInt64)) ||| (scalar.bit 54 <<< (3 : UInt64)) ||| (scalar.bit 58 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable2 digit)
  let digit := (scalar.bit 62) ||| (scalar.bit 66 <<< (1 : UInt64)) ||| (scalar.bit 70 <<< (2 : UInt64)) ||| (scalar.bit 74 <<< (3 : UInt64)) ||| (scalar.bit 78 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable3 digit)
  let digit := (scalar.bit 82) ||| (scalar.bit 86 <<< (1 : UInt64)) ||| (scalar.bit 90 <<< (2 : UInt64)) ||| (scalar.bit 94 <<< (3 : UInt64)) ||| (scalar.bit 98 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable4 digit)
  let digit := (scalar.bit 102) ||| (scalar.bit 106 <<< (1 : UInt64)) ||| (scalar.bit 110 <<< (2 : UInt64)) ||| (scalar.bit 114 <<< (3 : UInt64)) ||| (scalar.bit 118 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable5 digit)
  let digit := (scalar.bit 122) ||| (scalar.bit 126 <<< (1 : UInt64)) ||| (scalar.bit 130 <<< (2 : UInt64)) ||| (scalar.bit 134 <<< (3 : UInt64)) ||| (scalar.bit 138 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable6 digit)
  let digit := (scalar.bit 142) ||| (scalar.bit 146 <<< (1 : UInt64)) ||| (scalar.bit 150 <<< (2 : UInt64)) ||| (scalar.bit 154 <<< (3 : UInt64)) ||| (scalar.bit 158 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable7 digit)
  let digit := (scalar.bit 162) ||| (scalar.bit 166 <<< (1 : UInt64)) ||| (scalar.bit 170 <<< (2 : UInt64)) ||| (scalar.bit 174 <<< (3 : UInt64)) ||| (scalar.bit 178 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable8 digit)
  let digit := (scalar.bit 182) ||| (scalar.bit 186 <<< (1 : UInt64)) ||| (scalar.bit 190 <<< (2 : UInt64)) ||| (scalar.bit 194 <<< (3 : UInt64)) ||| (scalar.bit 198 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable9 digit)
  let digit := (scalar.bit 202) ||| (scalar.bit 206 <<< (1 : UInt64)) ||| (scalar.bit 210 <<< (2 : UInt64)) ||| (scalar.bit 214 <<< (3 : UInt64)) ||| (scalar.bit 218 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable10 digit)
  let digit := (scalar.bit 222) ||| (scalar.bit 226 <<< (1 : UInt64)) ||| (scalar.bit 230 <<< (2 : UInt64)) ||| (scalar.bit 234 <<< (3 : UInt64)) ||| (scalar.bit 238 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable11 digit)
  let digit := (scalar.bit 242) ||| (scalar.bit 246 <<< (1 : UInt64)) ||| (scalar.bit 250 <<< (2 : UInt64)) ||| (scalar.bit 254 <<< (3 : UInt64)) ||| ((0 : UInt64) <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable16 checkTable12 digit)
  acc

@[noinline] private def checkRow3 (scalar : Words) (acc : Jacobian) : Jacobian :=
  let digit := (scalar.bit 3) ||| (scalar.bit 7 <<< (1 : UInt64)) ||| (scalar.bit 11 <<< (2 : UInt64)) ||| (scalar.bit 15 <<< (3 : UInt64)) ||| (scalar.bit 19 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable0 digit)
  let digit := (scalar.bit 23) ||| (scalar.bit 27 <<< (1 : UInt64)) ||| (scalar.bit 31 <<< (2 : UInt64)) ||| (scalar.bit 35 <<< (3 : UInt64)) ||| (scalar.bit 39 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable1 digit)
  let digit := (scalar.bit 43) ||| (scalar.bit 47 <<< (1 : UInt64)) ||| (scalar.bit 51 <<< (2 : UInt64)) ||| (scalar.bit 55 <<< (3 : UInt64)) ||| (scalar.bit 59 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable2 digit)
  let digit := (scalar.bit 63) ||| (scalar.bit 67 <<< (1 : UInt64)) ||| (scalar.bit 71 <<< (2 : UInt64)) ||| (scalar.bit 75 <<< (3 : UInt64)) ||| (scalar.bit 79 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable3 digit)
  let digit := (scalar.bit 83) ||| (scalar.bit 87 <<< (1 : UInt64)) ||| (scalar.bit 91 <<< (2 : UInt64)) ||| (scalar.bit 95 <<< (3 : UInt64)) ||| (scalar.bit 99 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable4 digit)
  let digit := (scalar.bit 103) ||| (scalar.bit 107 <<< (1 : UInt64)) ||| (scalar.bit 111 <<< (2 : UInt64)) ||| (scalar.bit 115 <<< (3 : UInt64)) ||| (scalar.bit 119 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable5 digit)
  let digit := (scalar.bit 123) ||| (scalar.bit 127 <<< (1 : UInt64)) ||| (scalar.bit 131 <<< (2 : UInt64)) ||| (scalar.bit 135 <<< (3 : UInt64)) ||| (scalar.bit 139 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable6 digit)
  let digit := (scalar.bit 143) ||| (scalar.bit 147 <<< (1 : UInt64)) ||| (scalar.bit 151 <<< (2 : UInt64)) ||| (scalar.bit 155 <<< (3 : UInt64)) ||| (scalar.bit 159 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable7 digit)
  let digit := (scalar.bit 163) ||| (scalar.bit 167 <<< (1 : UInt64)) ||| (scalar.bit 171 <<< (2 : UInt64)) ||| (scalar.bit 175 <<< (3 : UInt64)) ||| (scalar.bit 179 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable8 digit)
  let digit := (scalar.bit 183) ||| (scalar.bit 187 <<< (1 : UInt64)) ||| (scalar.bit 191 <<< (2 : UInt64)) ||| (scalar.bit 195 <<< (3 : UInt64)) ||| (scalar.bit 199 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable9 digit)
  let digit := (scalar.bit 203) ||| (scalar.bit 207 <<< (1 : UInt64)) ||| (scalar.bit 211 <<< (2 : UInt64)) ||| (scalar.bit 215 <<< (3 : UInt64)) ||| (scalar.bit 219 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable10 digit)
  let digit := (scalar.bit 223) ||| (scalar.bit 227 <<< (1 : UInt64)) ||| (scalar.bit 231 <<< (2 : UInt64)) ||| (scalar.bit 235 <<< (3 : UInt64)) ||| (scalar.bit 239 <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable32 checkTable11 digit)
  let digit := (scalar.bit 243) ||| (scalar.bit 247 <<< (1 : UInt64)) ||| (scalar.bit 251 <<< (2 : UInt64)) ||| (scalar.bit 255 <<< (3 : UInt64)) ||| ((0 : UInt64) <<< (4 : UInt64))
  let acc := acc.addAffine (checkSelectTable16 checkTable12 digit)
  acc

namespace Jacobian

/-- FR0 v4(c) check comb: the same fixed-base comb schedule as `multiplyGenerator` (52 mixed additions, three
    doublings, full-scan masked lookups), but over its OWN code and its OWN separately stored precomputed G table
    (`checkTable0..12`, built at module initialization from distinct literal helpers, distinct structure types and
    distinct private functions). Signing (`multiplyGenerator`, and `multiplyGeneratorOffset` behind context views)
    never reads these tables, so a persistent corruption of signing's G table does not corrupt this computation.
    Equal by definition to `multiplyGenerator` (`Secp256k1.Spec.FR0Fast.multiplyGeneratorCheck_eq`, by `rfl`). -/
@[noinline] def multiplyGeneratorCheck (scalar : Scalar) : Jacobian :=
  let words := scalar.toWords
  let acc := checkRow3 words infinity
  let acc := checkRow2 words acc.double
  let acc := checkRow1 words acc.double
  checkRow0 words acc.double

end Jacobian
end Secp256k1
