UNAME_S := $(shell uname -s)
UNAME_M := $(shell uname -m)

CXX ?= c++
CC  ?= cc

CXXFLAGS := -O3 -std=c++17 -DNDEBUG -DUSE_ASM -DARCH_ARM64 -Ivendor/build -Ivendor/ffiasm
LDFLAGS  := -lpthread

ifeq ($(UNAME_S),Darwin)
  GMP_PREFIX ?= $(shell brew --prefix gmp 2>/dev/null || echo /opt/homebrew)
  MACOS_SDK  := $(firstword $(wildcard /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk /Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk /Library/Developer/CommandLineTools/SDKs/MacOSX15.5.sdk))
  CXXFLAGS += -arch arm64 -I$(GMP_PREFIX)/include $(if $(MACOS_SDK),-isysroot $(MACOS_SDK))
  LDFLAGS  += -arch arm64 $(if $(MACOS_SDK),-isysroot $(MACOS_SDK)) -B/usr/bin
  GMP_LIB  := $(GMP_PREFIX)/lib/libgmp.a
else
  # Raspberry Pi 4 (Linux aarch64) — prefer static libgmp.a for minimal VmPeak
  GMP_INC_DIR ?= $(firstword $(wildcard   /usr/include/aarch64-linux-gnu /usr/include))
  GMP_LIB     ?= $(firstword $(wildcard  ) -lgmp)
  CXXFLAGS += -I$(GMP_INC_DIR) -mcpu=cortex-a72
endif

OBJS := \
  build/fr.o \
  build/fr_generic.o \
  build/fr_raw_arm64.o \
  build/fq.o \
  build/fq_generic.o \
  build/fq_raw_arm64.o \
  build/alt_bn128.o \
  build/naf.o \
  build/splitparstr.o \
  build/misc.o \
  build/streaming_prover.o

all: build/streaming_prover

build:
	mkdir -p build

build/fr.o: vendor/build/fr.cpp | build
	$(CXX) $(CXXFLAGS) -c $< -o $@

build/fr_generic.o: vendor/build/fr_generic.cpp | build
	$(CXX) $(CXXFLAGS) -c $< -o $@

build/fr_raw_arm64.o: vendor/build/fr_raw_arm64.s | build
	$(CC) -c $< -o $@

build/fq.o: vendor/build/fq.cpp | build
	$(CXX) $(CXXFLAGS) -c $< -o $@

build/fq_generic.o: vendor/build/fq_generic.cpp | build
	$(CXX) $(CXXFLAGS) -c $< -o $@

build/fq_raw_arm64.o: vendor/build/fq_raw_arm64.s | build
	$(CC) -c $< -o $@

build/alt_bn128.o: vendor/ffiasm/alt_bn128.cpp | build
	$(CXX) $(CXXFLAGS) -c $< -o $@

build/naf.o: vendor/ffiasm/naf.cpp | build
	$(CXX) $(CXXFLAGS) -c $< -o $@

build/splitparstr.o: vendor/ffiasm/splitparstr.cpp | build
	$(CXX) $(CXXFLAGS) -c $< -o $@

build/misc.o: vendor/ffiasm/misc.cpp | build
	$(CXX) $(CXXFLAGS) -c $< -o $@

build/streaming_prover.o: src/streaming_prover.cpp | build
	$(CXX) $(CXXFLAGS) -c $< -o $@

build/streaming_prover: $(OBJS)
	$(CXX) $(CXXFLAGS) $(OBJS) $(GMP_LIB) $(LDFLAGS) -o $@

clean:
	rm -rf build
