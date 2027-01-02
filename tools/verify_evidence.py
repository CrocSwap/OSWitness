"""Resolve every v0.2 citation without adding deployment data to the source tree."""
from pathlib import Path
import argparse
import hashlib
import re

LEDGER = Path("OSWitness/Linux/Ledger")
REF = re.compile(r"\[v0\.2/(\w+)/([.\w]+)/([0-9]+)\]")
KEYS = "f07ab6d6dcb97e33d32d32c29c6e53e0bcb90260ae98719ac03e0b5985f66a19"
ARCHIVE = "19953e099e1300af2d048cb5a17f1c6c8261e7234f08b3de87d7ec65acf2f6b6"


HOST = Path("deploy/hosts/gb10/premises.tsv")
HOST_SHA = "25d2356e6d34fde495f086c9ba202f8bc65576f21f3c69985d9dde00f8fb67ca"

# Verdict changes Doug signed after the v0.2 archive. Only pending -> accepted, only these ids.
SIGNED = "D2633"
SIGNED_LEDGER = {"OSWitness.Linux." + c for c in (
    "ContentKept", "RseqCsOnlyZero", "RseqWritable", "SilentSegv", "SilentK", "RseqRedirect",
    "leBytes", "vdsoWord", "dmbIshld", "ldrUImmClass", "ldpSOffClass", "SeqlockLoop.ok",
    "vdsoSeqlockLoops", "ldStGroup", "ldrLocFields")}
SIGNED_HOST = {
    "D-EXTDEBUG", "D-VHE", "D-NORME", "D-NOFWFIRST", "D-NOPERF", "D-IDVIEW", "D-FIRMWARE-EL3",
    "D-NORMALLEAF", "D-READDESCDISJ", "D-NORESIDUAL", "D-TLBMAINT", "D-HWAFDBM", "D-LINUXMAP",
    "D-R1-COMPACT", "D-R1-NUMABAL", "D-R1-KSM", "D-R1-THP", "D-R1-HOTPLUG", "D-SEALRES-OS",
    "D-NOPTRACE", "D-VDSO"}

# Host rows added after the v0.2 archive, with the SHA-256 of the whole row. They cite no archived evidence.
# This fixes their text. It does not judge their evidence.
ADDED_HOST = {
    "D-SIMD-ENABLED": "e32cc7786bfc80ccca472cb79eb3dbd7283dd5f737d405af289131e5f8dc1dfa",
    "D-LINUXMAP-WALK-ALL": "3e810deba3a5ee27a53b96ff62b40a7dca3065fd72d2729bde280337e443b32a",
    "D-LINUXMAP-PAGES-ALL": "c485eff1c0a37d0e780e9fe3ff09f5ac4a1cff2df1030f3aa1febc7296e0b86c",
    "D-NO-LOREGION": "1c4e6455067f5e1cf9dfe47ca2ab4c3af50609941e1ad916a51e7989984f6992",
}

# Archived host rows whose text Doug signed again, with the ruling and the SHA-256 of the whole new row.
RESIGNED_HOST = {
    "D-R1-HOTPLUG": ("D4299", "69972d36ca3b45bea12feffd960f2e49b4404c82cdfeb3bdfacb4ced92ac0091"),
    "D-NOPTRACE": ("D4299", "4cd2f7f3f2375b25b3768cadf87603c72d281eceaa39d19f96cd6d77843458bc"),
    "D-R1-COMPACT": ("D4299", "403af6ebcb21272bb2dc77ef259ef6bc7698a64e58fe61231d2195455f8974f8"),
}

# Signed rows whose text was corrected and which are pending again (Doug D3871, D3875, D3920, D6160), with the SHA-256 of the
# whole row. This fixes their text. A new signature moves the row out of this list.
REOPENED_HOST = {
    "D-VHE": "133524c03c8e6b1c4061036e81832b7521325b5a3b3b0c39f1313b42aa0294b7",
    "D-TLBMAINT": "1691659e7e58c884009e54265f68950c5e30eeb35185d203fa5e40926a45ac7a",
    "D-NOFWFIRST": "afe3e6a016f67c339f1fab11b7576cc53bf6e4f87d3b70b65fbbce7592f36fcf",
    "D-R1-THP": "a36b1a8feb2b9d9147849f0566f1480bef0e878cdb616a88a7b6aedc0d096d01",
    "D-NOPERF": "001c8054368e99fd39babf3cac54c066c9716a5a0afd47c6216f862cac32e47e",
    "D-SEALRES-OS": "5c14e0a8a038d0a5c1a82e8f5f63af9d308c70761c7c7dab9cad060bc3266fed",
}
# Ledger rows accepted with a signature on their new text, with the SHA-256 of the whole row.
RESIGNED_LEDGER = {
    "OSWitness.Deploy.Trust":
        "16ab109b76188b88b53b9070464dedd3e630709c83ef2410c70c7765558c33d6",
    "OSWitness.Standard.SealLink.EndLaws":
        "54e8a900a4345f1f87423fc5a5a4473df10a6c5a7788d06b17bab5721a31a00b",
    "OSWitness.Linux.getrandomWrites":
        "8fad3602ecd25c27c9e20db2c59444c1ef1a95fc5b5aa5cd8b348749c1ca863c",
    "OSWitness.Linux.ecSignal":
        "30d760747bbd41a81c0ca42ea0f255aace5d95b8f497403ab03e0dc1bc8ffc95",
    "OSWitness.Linux.RseqWritable":
        "21e6a4c11d0999a376edaa2f31bfc2c3998df7be3f59c0fcf7be3d30dc311db8",
    "OSWitness.Linux.RseqCsOnlyZero":
        "ec9a5333d1e4d53cc6bb1ac8d2709716eca91e134d3e2d0f0c838a8e2d39df5c",
    "OSWitness.Linux.SilentSegv":
        "4372501b264f8e0e72287123bcffb79136f5ea87dcc67d8e8eb958c8e571815b",
    "OSWitness.Linux.threadKill":
        "c49f7bc3ddd103654f749093b7aa1af0db3b2fe63ab102a5eece42c030f39581",
}
REOPENED_LEDGER = {
    "OSWitness.Linux.closeFlushErrnos":
        "b8212e1010a37544e3edc37005cac216d2706f20904cb70398d4bdc32f9b3e2f",
    "OSWitness.Linux.sigreturnWith":
        "b2ea0845989598aa12c0678adfb2e05ae174b3604122ed94dee66e6934f13b7d",
    "OSWitness.Linux.linuxRowList":
        "ffade3098245e4c932965381b7bb50e60bfe873f20c6debabb1f1018bec66782",
    "OSWitness.Linux.linuxExits":
        "a251e6dcbe64dfd1796fb50dcef82b40e60db9b0c5627750a9c3cad2fd1ea79c",
    "OSWitness.Linux.fcntlRow":
        "40f80da980da2a40d60171b9d601c4745c8542d94b59320822ec82654aa34154",
    "OSWitness.Linux.wordRule":
        "d68e49bf89f1f1e26d483d88ae8d1430e8d9d3c882304d76e4b5c1dae5dc7a54",
    "OSWitness.Linux.gb10Faults":
        "f733d2a14f0349cde78fafb3c03ea4e96cd9d850cb2940ea18a5430a41149bb2",
    "OSWitness.Linux.ContentKept":
        "3b2ea886fc29925a03d8aeab3e865228a7e20af9bac1219210a2d7c70350d3c3",
    "OSWitness.Linux.RseqCsCleared":
        "5000d8b58bec3934e719fd7539b70fcea1781c0a3b8f518e5f91ae4156b4e04a",
    "OSWitness.Linux.rseqRow":
        "d59b2d84849af1b29da0782afd972467d0bac21c63aabcf517e3ddf6ddfc3b44",
    "OSWitness.Linux.linuxCalls":
        "7479cb06de28369b3133988fd0bab561e3c1033356614f0dfe49697c59d8273e",
    "OSWitness.Linux.linuxSyncOf":
        "80537d4a0e19b68d99f0b49f47b802d907abe7edb147363f6484ad0590475f40",
    "OSWitness.Linux.exitRow":
        "1cebbd33c397ad5cac13eb0ada0c0918b71273d98801d538c9371bcc077d2a53",
    "OSWitness.Linux.dataPerms":
        "34d31372760b214b0e38d7fe91cfa32ece7a384e0a12768fccd574f5aa191da8",
    "OSWitness.Linux.protPerms":
        "2d71038bec6161bec479c60855e300baf4a5af138fb6ee68b7c2ab99750764d2",
    "OSWitness.Linux.Exec.File.read":
        "cb166f0b1baacd3f90b9aab1df854cabd8aa9a5aa3ed406664308de0bed80a62",
    "OSWitness.Linux.LowestFreeFrom":
        "52f3e8abe3cfa5d2d268dab475293ba8ec98c87de5f5db549e10154660e3e657",
    "OSWitness.Linux.vvarWordStep":
        "2c3006971934d140d96d659ba78c99480427897474910a8c7d4e27290b209fed",
    "OSWitness.Linux.exitGroupRow":
        "7cdbd7f00a5947484e373f9d9875c9383b8002915a573617b7dc40a308663748",
    "OSWitness.Linux.LaunchRegs":
        "12bfc74002b9fa32b2e05d09175629571d1ee014a8651d3d6dff911b0d11ae86",
    "OSWitness.Linux.exitWords":
        "3f2dfa33b4570be6eb04357872e8d8b5adb76563456100a9e211a35172fa9856",
    "OSWitness.Linux.robustWords":
        "3f2379161f9c0db4febe77c91efc52e84d3f00feea00dcb8618839e533314815",
    "OSWitness.Linux.seccompRow":
        "aac051891ab2f84e23d97aacf72da0f87f9222405a0c9391dbf3f895451dd680",
    "OSWitness.Linux.WaitShape":
        "ce623730ec79f96554560ef194ee9aa10ec737647da616838d380560a1394df8",
    "OSWitness.Linux.cloneNewThread":
        "e6c51953f0c1a0108ec48132b851fd11ebab4b5177a00ecc79cd9bbc0f3ec594",
    "OSWitness.Linux.cloneEffect":
        "1d7cfddaf810b9bd157a29b834af38fafa51bef2160735d92e2a9c694d7556a7",
    "OSWitness.Linux.clone3Row":
        "766ddbf7906fcc0a7061aa70687cd4d70dce90507dbae92c681b7c9f74eabb7c",
    "OSWitness.Linux.cloneRow":
        "ffb579933e8d0fb7974c24d6f98cf39d94ff7cabc675f01dd1ea0ea29d1d8f31",
    "OSWitness.Linux.prctlRow":
        "1b9d06340253bdeb29163634f3f8fc28ed2bf7a83eaf8156e7930da9116bc9de",
    "OSWitness.Linux.epollPwaitReads":
        "5246917ec09d6e4c6ad1e779f239641993979ef55e497c52b2041d392f88aa17",
    "OSWitness.Linux.epollCtlReads":
        "236edf344a7a504a71b3a8e4be35406bfafbe5860c176efb03490cf239372e20",
    "OSWitness.Linux.park":
        "bc4f784ac5d1534db89acc1ab75799ebde2de005c692d8431d837a211a3c5e08",
    "OSWitness.Linux.newfstatatRow":
        "0972ca6e57fae93781e631810d5594a894a8dc9d10bdc5a1b97c6e8f4892bf9b",
    "OSWitness.Linux.fstatRow":
        "555e42357920fc6d4ed9429b3f9f90cf36e6adaaf3de4b176f90e647d83ea5fe",
    "OSWitness.Linux.statRow":
        "6f77159b10d366fd8083a198e0bec936c8c39f5e08c2324cf088d9744c823192",
    "OSWitness.Linux.schedSetschedulerRow":
        "fe1f85136fc391418378f17674a476f62534269921662996df40e7c962a94968",
    "OSWitness.Linux.seccompErrnos":
        "b22b4fb0953f66f223e17c9da1a0e844bb478da5f9f0e4c430d68cc5124c193f",
    "OSWitness.Linux.prctlErrnos":
        "c93b8052e4438e8eed58b96423849b27ba0af48d85929e8d516c79bb3e4386e9",
    "OSWitness.Linux.TableLaws.OutKept":
        "189d1218db2e9b40b8c7922c9c59aba1300f66f8ffb00b4bfe35d6fff1c08f4d",
    "OSWitness.Linux.b2OutputCalls":
        "61817627b4d21f6045454951686728d37aca0fd96a7c7493ddef4b290fd5db21",
    "OSWitness.Linux.linuxOutputCalls":
        "5b48b449dfd4fe3d566a4875d90556ad574be8db4c0e400de61a087e72281519",
    "OSWitness.Linux.specialSplitAt":
        "82e87c13da15e1dfd586e7cc04140048482b66427f9aaef4be7b8972673072d7",
    "OSWitness.Linux.closeErrnos":
        "9655e791307daac8b32210a60e8542af70189cb93a78568204c9e28f608e0058",
    "OSWitness.Linux.writeReads":
        "97c9d17d0dc00bd2bf62aebf622ecece83d11cf4ee84497a0578a70e8bed9130",
    "OSWitness.Linux.readReads":
        "a230138d62730250b2e8b125c1d98d3228c05d5eaf75e934c800db8b9d38aeec",
    "OSWitness.Linux.lseekRow":
        "057ea02a1d1c2da8b7bd4a071c755b68ffec01a1faa3b9a26b770ed4b3c1212b",
    "OSWitness.Linux.fcntlErrnos":
        "65293d3e508c635b8c517318657694ae4af7ba68d0fefba05fe668b8b1d18323",
    "OSWitness.Linux.sigactionRow":
        "de1ec29793382a6f2f6fd9e799c08f2805453ffd6396fd39a0883e52ae2d26f8",
    "OSWitness.Linux.sigaltstackRow":
        "9730f2319933079c106b8b6033837233745653b9c481a56bb893c5983f432543",
    "OSWitness.Linux.sigprocmaskRow":
        "8dbfb4b8963cd21176ab511c9750b2550be726d64479e649a3a366f970f7d547",
    "OSWitness.Linux.externalKillSigs":
        "d51b0036123cf2ad4b285d81364e73bf2b177028bd232e3f06f4894d770455ad",
    "OSWitness.Linux.readlinkatRow":
        "8db0d8761411ea78cd27bc0917c329b8e75aa3189a98e546b2ef80bab2debe2f",
    "OSWitness.Linux.futexRow":
        "fcc9af226e85380d9d5286db27b24207dc6a4db237082f60578bfa9fbd638c07",
    "OSWitness.Linux.unmodelledCalls":
        "0aaa523d6eaa0e3cd15ec12f20b29d49d7a579b4fb05b40a5af55a9ba65da335",
    "OSWitness.Linux.Dequeued":
        "22f4bb240c2550b85004f907958071c7fb401f61e2d5939be89a75b91d81919d",
    "OSWitness.Linux.NoHandler":
        "2b5d9806f7d97f1467f6eb59abd74e53c1f6eb51d2ff61c6a69c437055f99116",
    "OSWitness.Linux.schedSetaffinityRow":
        "fdd32a91ed4dbef7fba6f92bf51d6c5597576ebcdc148fa436dc52016a379ba0",
    "OSWitness.Linux.clockNanosleepRow":
        "ede4a128ea3790312262588dbf3f3fb065d79e464d5952dcb7ff7188c8cba3f7",
    "OSWitness.Linux.killErrnos":
        "4fc4dbde9870749e6424ad59b5583cdf532e519defce1c9e840060e575b55380",
    "OSWitness.Linux.futexWaitErrnos":
        "efc90b532a3a2ee6bcef370eb0f434770ab43281be0320d07cc7e1648aca9aa5",
    "OSWitness.Linux.madviseErrnos":
        "63b0b57eb9b8c95c6fe744ec43476948f980162710c42da616ed70fad2197976",
    "OSWitness.Linux.cloneErrnos":
        "1d28f6e9ff3ccc7e037dca80f0eeecc14aee953c2dfa8d68087e4f62ead5aa23",
    "OSWitness.Linux.mmapErrnos":
        "7f03dcc948f29979a668f1965e1d260970fa70db88f24a42a14d10ef8bfb6be5",
    "OSWitness.Linux.mprotectErrnos":
        "90753d1c1125fe2d7a16c549894722c2b4be7126c6d5e6d78078769f959a234a",
    "OSWitness.Linux.munmapErrnos":
        "1bac16cf1b40eb32e4f2f32383f628c9726262d4d9adb7ceb21a8d2d5caa719b",
    "OSWitness.Linux.waitErrnos":
        "9d0e6426ff86f7d55153bb8d6bcec884f1989026028552e02178660c9a0d4b95",
    "OSWitness.Linux.fstatErrnos":
        "83d3f0db7a1f66f87ae22d21395ef1100ddd91fbcadc4d85c8265c74e32fdcc3",
    "OSWitness.Linux.newfstatatErrnos":
        "0b3d23c6202ebe804d98bbe7313b97ef50f25e448620dabbeeaa1c8d87b3ba75",
    "OSWitness.Linux.faccessatRow":
        "e471ee06c4ea018204fdb91378d37b0dd49527ddb6d170ac9e9225e0f414f103",
    "OSWitness.Linux.openatErrnos":
        "c9d97c53010a9b9b663de3a44f8b2db2a738db77028ccecf08bb45858773695f",
    "OSWitness.Linux.SentThr":
        "32c85a7ddcb8352a3cc269d6e06912af4685775e28d2dbe1d51e45decec371d6",
    "OSWitness.Linux.SentProc":
        "7191f420ec114fd2375c82c1c2cb1a32eeaa041c9b854e9d0d1ea3dfc3cf8b92",
    "OSWitness.Linux.silentWith":
        "5c33379c398f2c0550cf6efaaf9037c9aa7dd1a621918a1aefa2512bdd9c5ceb",
    "OSWitness.Linux.readErrnos":
        "b7cb5c4c9627610ef09181002b2d6dd0d28f28d80cae33215f2197d7b1fed7eb",
    "OSWitness.Linux.getdents64Row":
        "bca5a9f0f244ef71f4656b10bf5351eea37458b271f0d2f64a8aa7c2f1ee71ff",
    "OSWitness.Linux.unmodelledRow":
        "63cabc9aef3f523d70a42a9fc9dfef287c61d22efa434bd43a7fb4c2c5d7a06a",
    "OSWitness.Linux.readRow":
        "aa5b58790feae6d1c8fb8d4315ba87ce57098d1197f7cb03baec82f6691bf78c",
    "OSWitness.Linux.closeRow":
        "d08a107821a38018bb1daba3dfdb4edc794d139b25429f9fbb15dd1ec396f898",
    "OSWitness.Linux.shutdownRow":
        "19440cd500820349662b28dd0020469f0d148a1cd73bbbb739c7a02662fa68ad",
    "OSWitness.Linux.ioctlRow":
        "ec05f71d7671511fa1d001e73b345523d42a96d6da8a583141a1a7d1abcd3bf3",
    "OSWitness.Linux.epollPwaitRow":
        "41285140a2fb516d9966b3e992a8779810dfd80d767c3770979ce48cf27c7c98",
    "OSWitness.Linux.syncECs":
        "647c632ed454153be2f14091d369c3886975e1c3901162fbfaaf7762ba10eee6",
    "OSWitness.Linux.accessTrapEC":
        "8f2235867a413ada2f2a8c4938e6d03cc4dbed4dff367da017b44bb8476f3cb4",
    "OSWitness.Linux.RseqRedirect":
        "be60a15e5868b2c36afe9a7245b8827e3c93fb83b4d86578b3a18b41fbacd53f",
    "OSWitness.Linux.classifyWith":
        "c52e7a4e4f2b8ec4a2ead65ddb8ecbf93f3ac673ad57da7bf7e3fed3a94eb6ec",
    "OSWitness.Linux.mmapRow":
        "3c267926036a5b43d6b889cffa946a4f625593e8644b414c1d679a52defb53a4",
    "OSWitness.Linux.mremapRow":
        "bca306a6ca03d9104b6d020acfb7b8ba03aae44cf50cd06c520143a3c3371bef",
    "OSWitness.Linux.writeErrnos":
        "78cc69b0cd2aac536bbf4980de5e1103746990a61548340ae5c6bb8f4514fedf",
    "OSWitness.Linux.writeRow":
        "92b11a340933851881fd5afc93a615309b34350c9abda7429a383ed28e9efad2",
    "OSWitness.Linux.linuxSeccomp":
        "36d0c0c05c7b190b1c4fcfcc6886a7f4e59bf9c6d71e0d10d18df315ccf8c41d",
    "OSWitness.Linux.SilentK":
        "185e3d35b75b1981d0d01b6f2e0ba9b3f21227556952137cf1639f9137edf592",
    "OSWitness.Linux.prlimit64Row":
        "683e1a1d42ab86012b2bfacb9d4e21c08adffdaf541e05e44ca60dcb95c30615",
    "OSWitness.Linux.provided":
        "32ab7eacb115e07d57ff1ee0655e353c5601a171f3c170aad0caa275f63d16ec",
    "OSWitness.Linux.FrameWritten":
        "37b177f331761c7717c08512968ccf714070f800139e00fa4c615d2fbd6a63d6",
    "OSWitness.Linux.HandlerEntry":
        "1f619f8a106dafc09128daae435dd51c790e266919f22fc7c8b4418677945c0b",
    "OSWitness.Linux.frameFailWritesWith":
        "fc9dd90ea807f7be0133cbf9ec36cfa2d61c4c1402c8a69b1046c5d0722a3ddc",
    "OSWitness.Linux.mprotectRow":
        "a0ec88d182cda1c4bb5dd0fbaf1bd9926390af1269b787847c67b093de8cc95b",
    "OSWitness.Linux.brkRow":
        "a78b66306bac2498eb5de773868dc13c8974f64fd566f6eb644ca20aa873e18b",
    "OSWitness.Linux.privateBacking":
        "f8bb63c59340df9a6d9fd09074f013b112d0de3c829fa63e85385e5b6570969a",
    "OSWitness.Linux.VvarMapped":
        "cf72d5dcf03ee86e29e499e17dd850c6ea473e13fb613a3fa60bb7d3bcc58011",
    "OSWitness.Linux.munmapRow":
        "c82af63376fb07290918c596026ab9f6262d4084195e05b4997797730fd1aec0",
    "OSWitness.Linux.madviseRow":
        "c85eb62ef0fd76aca23b86594c9805b9446ca1fa2f5c642221bfefde3ffebcc8",
    "OSWitness.Linux.openatRow":
        "fd90735d9b357c7cf1b01e8cf9efd91133b33d9e3d34e70d0de407bcb60e1b14",
    "OSWitness.Linux.writevRow":
        "ab846bb992e2455def17a8dafe13d67c70a3ccc3252a558fb45578d9f3fa6836",
    "OSWitness.Linux.frameFields":
        "7eeb5afe5951f096e7bf0dfec31e00b2dfa02aafd240b22bc7878ec8bd73bdb1",
    "OSWitness.Linux.frameFailsWith":
        "eee92576620594471e083ae3395f491cbddb0abe92fbf79126cf371d9772d591",
    "OSWitness.Linux.linuxSignals":
        "ca7cedfb41bce76711dba3cf92642080b8953294194ab4c1687bbbd11c2c84fa",
    "OSWitness.Linux.killRow":
        "60156296c0f2d1504f5d76bd0b814c65e36bef6b3d9c739db769c0002578d23b",
    "OSWitness.Linux.tkillRow":
        "f351b39d054fd0852d558a4fa4d0c1264aa6631e36171dc7df3b13db286027d2",
    "OSWitness.Linux.tgkillRow":
        "c71dda6524e150450dc844f5e9682d9fe18dc16d5827a071d7126f5e066ae20d",
    "OSWitness.Linux.linuxRow":
        "6b88f5e95a43097758c9def50a3a416f333358c04015a3a66f869d8d02239f23",
    "OSWitness.Linux.WriteErrPost":
        "fd740462dcc2b10c46266acf0712adca1744bf6965c40beb1e1c704b3fde800c",
    "OSWitness.Linux.linuxLaunch":
        "0c4455db5af1e5124a42f2be428f58bb661ad51c721e4e426f27d6f92586d14f",
}


def host_signed(x, y):
    if x[0] in REOPENED_HOST:
        return y[6].startswith("pending (")
    if x[0] in RESIGNED_HOST:
        return y[6] == f"accepted (Doug {RESIGNED_HOST[x[0]][0]}; text before: Doug {SIGNED})"
    return (x[0] in SIGNED_HOST and x[6].startswith("pending")
            and y[6] == f"accepted (Doug {SIGNED} signed batch; was: {x[6]})")


def ledger_signed(clause, old, new):
    if clause in REOPENED_LEDGER:
        return old[3] == new[3] and new[4] == "pending"
    if clause in RESIGNED_LEDGER:
        return old[3] == new[3] and new[4] == "accepted"
    return (clause in SIGNED_LEDGER and old[3] == new[3]
            and old[4] == "pending" and new[4] == "accepted")


def premises(root, show):
    path = root / HOST
    if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != HOST_SHA:
        raise ValueError("wrong archived host premises")
    old = path.read_text().splitlines()
    current = (Path(__file__).resolve().parents[1] / HOST).read_text().splitlines()
    if old[0] != current[0]:
        raise ValueError("host premise schema changed")
    hits = []
    added = current[len(old):]
    if {r.split("\t")[0]: hashlib.sha256(r.encode()).hexdigest() for r in added} != ADDED_HOST or (
            len(added) != len(ADDED_HOST)):
        raise ValueError("missing, changed or unexpected added host premise")
    for a, b in zip(old[1:], current[1:len(old)], strict=True):
        x, y = a.split("\t"), b.split("\t")
        if len(y) != 8 or any(x[i] != y[i] for i in (0, 1, 2, 4, 7)) or (
                x[6] != y[6] and not host_signed(x, y)):
            raise ValueError("changed premise identity, owner, verdict or level")
        if x[0] in RESIGNED_HOST and hashlib.sha256(b.encode()).hexdigest() != RESIGNED_HOST[x[0]][1]:
            raise ValueError("changed text of a host premise signed again")
        if x[0] in REOPENED_HOST and hashlib.sha256(b.encode()).hexdigest() != REOPENED_HOST[x[0]]:
            raise ValueError("changed text of a reopened host premise")
        if b.count("[v0.2") != 2:
            raise ValueError("host citation count")
        for i in (3, 5):
            if f"[v0.2/premises/{x[0]}/{i}]" not in y[i] or not x[i]:
                raise ValueError("missing host reference")
            if x[0] == show:
                hits.append((i, x[i]))
    print("Verified identity, owner, verdict, level and citations of", len(old) - 1, "archived host premises")
    print("Verified the fixed text of", len(added), "host premises added later, not their evidence")
    return hits


def archive(root):
    """Hash paths and lengths as well as contents. Reject extra and missing records."""
    h = hashlib.sha256()
    files = {}
    for path in sorted((root / LEDGER).glob("*.tsv")):
        if path.is_symlink():
            raise ValueError(path)
        data = path.read_bytes()
        h.update(path.name.encode() + b"\0" + len(data).to_bytes(8, "big") + data)
        files[path.name] = data.decode().splitlines()[1:]
    return h.hexdigest(), files


def verify(root, show=None):
    digest, files = archive(root)
    if digest != ARCHIVE:
        raise ValueError("incorrect evidence bundle")
    keys = set()
    reopened = set()
    resigned = set()
    hits = premises(root, show)
    ledger = Path(__file__).resolve().parents[1] / LEDGER
    if any(p.is_symlink() for p in ledger.glob("*.tsv")):
        raise ValueError("linked ledger")
    if {p.name for p in ledger.glob("*.tsv")} != set(files):
        raise ValueError("wrong ledger table set")
    for name, original in files.items():
        old = {l.split("\t")[0]: l.split("\t") for l in original}
        if len(old) != len(original):
            raise ValueError("duplicate archived row")
        seen = set()
        for line in (ledger / name).read_text().splitlines()[1:]:
            cells = line.split("\t")
            if cells[0] in seen:
                raise ValueError("duplicate clause")
            seen.add(cells[0])
            if cells[0] in REOPENED_LEDGER:
                if hashlib.sha256(line.encode()).hexdigest() != REOPENED_LEDGER[cells[0]]:
                    raise ValueError("changed text of a reopened ledger row")
                reopened.add(cells[0])
            if cells[0] in RESIGNED_LEDGER:
                if hashlib.sha256(line.encode()).hexdigest() != RESIGNED_LEDGER[cells[0]]:
                    raise ValueError("changed text of a ledger row signed again")
                resigned.add(cells[0])
            for i, field in enumerate(cells):
                if "[v0.2" not in field:
                    continue
                if field.count("[v0.2") != 1:
                    raise ValueError("ambiguous citation")
                ref, = REF.findall(field)
                if ref != (Path(name).stem, cells[0], str(i)):
                    raise ValueError("wrong evidence key")
                value = old[cells[0]][i]
                if not value or (old[cells[0]][3:5] != cells[3:5]
                                 and not ledger_signed(cells[0], old[cells[0]], cells)):
                    raise ValueError("missing evidence or changed verdict")
                if cells[0] == show:
                    hits.append((i, value))
                keys.add((name, cells[0], i))
    if reopened != set(REOPENED_LEDGER):
        raise ValueError("missing reopened ledger row")
    if resigned != set(RESIGNED_LEDGER):
        raise ValueError("missing ledger row signed again")
    if hashlib.sha256(repr(sorted(keys)).encode()).hexdigest() != KEYS:
        raise ValueError("incomplete or unexpected citations")
    if show and not hits:
        raise ValueError("no matching references")
    for i, value in hits:
        print(i, value)
    print("Verified", len(keys), "archived fields")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("--show", help="print archived fields for this exact clause")
    a = p.parse_args()
    verify(a.archive, a.show)
